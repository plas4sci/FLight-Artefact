(* Equivalence of the FLight reference interpreter (flightInterpreter.v)
   with the Ott-generated semantic rules (flightnew.v).
 *)

Require Import flightnew.
Require Import flightInterpreter.
Require Import Arith.
Require Import Bool.
Require Import List.
From Stdlib Require Import ZArith.ZArith.

Open Scope nat_scope.

(* ===================================================================== *)
(* 0. Agreement between the Ott Parameters and the interpreter's *_fn    *)
(* ===================================================================== *)

Definition res_to_option {A : Type} (r : res A) : option A :=
  match r with
  | Ok a => Some a
  | Err _ _ => None
  end.

Axiom evalUnOp_agree :
  forall op val, evalUnOp op val = res_to_option (evalUnOp_fn op val).
Axiom evalBinOp_agree :
  forall op v1 v2, evalBinOp op v1 v2 = res_to_option (evalBinOp_fn op v1 v2).
Axiom loopCond_agree :
  forall z1 z2 z3, loopCond z1 z2 z3 = res_to_option (loopCond_fn z1 z2 z3).
Axiom arrayLoc_agree :
  forall bid off mt vl,
    arrayLoc bid off mt vl = res_to_option (arrayLoc_fn bid off mt vl).
Axiom bplSize_agree : forall bnds, bplSize bnds = bplSize_fn bnds.

(* ===================================================================== *)
(* 1. Helper functions: iff with the Ott helper relations                *)
(* ===================================================================== *)

(* --- environments, memory, cells ------------------------------------- *)

Lemma LookupL_fn_iff : forall (env : L) (v : x) (l : ell),
  LookupL env v l <-> lookupL_fn env v = Some l.
Proof.
  intros env v l. split.
  - intros H.
    induction H as [L5 x5 ell5 | L5 x' ell' x5 ell5 Hneq Hlk IH].
    + simpl. rewrite Nat.eqb_refl. reflexivity.
    + simpl. destruct (Nat.eqb _ _) eqn:E.
      * apply Nat.eqb_eq in E. contradiction.
      * exact IH.
    - revert v l.
      induction env as [| rest x' loc IH]; intros v l H; simpl in H.
      + discriminate.
      + destruct (Nat.eqb _ _) eqn:E.
        * apply Nat.eqb_eq in E.
          inversion H; subst.
          apply LkL_Hit.
        * apply Nat.eqb_neq in E.
          apply LkL_Skip.
          -- exact E.
          -- apply x'. exact H.
Qed.

Lemma InDomL_fn_iff : forall var env,
  InDomL var env <-> inDomL_fn env var = true.
Proof.
  intros var env. split.
  - intros H.
    induction H as [x5 L5 ell5 | x5 L5 x' ell5 Hin IH].
    + simpl. rewrite Nat.eqb_refl. reflexivity.
    + simpl. rewrite IH. apply Bool.orb_true_r.
  - induction env as [| rest IH y loc]; intro H; simpl in H.
    + discriminate.
    + apply Bool.orb_true_iff in H. destruct H as [E | H].
      * apply Nat.eqb_eq in E. subst.
        apply InDom_Hit.
      * apply InDom_Skip.
        apply IH. exact H.
Qed.

Lemma NotInDomL_fn_iff : forall var env,
  NotInDomL var env <-> notInDomL_fn env var = true.
Proof.
  intros var env. split.
  - intros H.
    induction H as [x5 | x5 L5 x' ell5 Hneq Hnot IH].
    + unfold notInDomL_fn. reflexivity.
    + unfold notInDomL_fn in IH |- *.
      simpl.
      apply Nat.eqb_neq in Hneq.
      rewrite Hneq.
      simpl. exact IH.
  - induction env as [| rest IH y loc]; intro H;
      unfold notInDomL_fn in H; simpl in H.
    + apply NInDomL_Empty.
    + apply Bool.negb_true_iff in H.
      apply Bool.orb_false_iff in H.
      destruct H as [E H].
      apply Nat.eqb_neq in E.
      apply NInDomL_Skip.
      * exact E.
      * apply IH.
        unfold notInDomL_fn. rewrite H. reflexivity.
Qed.

Lemma MemLookup_fn_iff : forall cm off val,
  MemLookup cm off val <-> memLookup_fn cm off = Some val.
Proof.
  intros cm off val. split.
  - intros H.
    induction H as [m5 d5 v5 | m5 d' v' d5 v5 Hneq Hlk IH].
    + simpl. rewrite Nat.eqb_refl. reflexivity.
    + simpl. destruct (Nat.eqb _ _) eqn:E.
      * apply Nat.eqb_eq in E. contradiction.
      * exact IH.
  - revert off val.
    induction cm as [| rest IH d w]; intros off val H; simpl in H.
    + discriminate.
    + destruct (Nat.eqb off d) eqn:E.
      * apply Nat.eqb_eq in E.
        inversion H; subst.
        apply MemLk_Hit.
      * apply Nat.eqb_neq in E.
        apply MemLk_Skip.
        -- exact E.
        -- apply IH. exact H.
Qed.

Lemma InDomMem_fn_iff : forall off cm,
  InDomMem off cm <-> inDomMem_fn cm off = true.
Proof.
  intros off cm. split.
  - intros H.
    induction H as [d5 m5 v5 | d5 m5 d' v' Hneq Hin IH].
    + simpl. rewrite Nat.eqb_refl. reflexivity.
    + simpl. rewrite IH. apply Bool.orb_true_r.
  - induction cm as [| rest IH d w]; intro H; simpl in H.
    + discriminate.
    + apply Bool.orb_true_iff in H. destruct H as [E | H].
      * apply Nat.eqb_eq in E. subst.
        apply InDomMem_Hit.
      * destruct (Nat.eq_dec off d) as [Heq | Hneq].
        -- subst. apply InDomMem_Hit.
        -- apply InDomMem_Skip.
           ++ exact Hneq.
           ++ apply IH. exact H.
Qed.

Lemma MemUpdate_fn_iff : forall cm off val cm',
  MemUpdate cm off val cm' <-> memUpdate_fn cm off val = cm'.
Proof.
  intros cm off val cm'. split.
  - intros H.
    induction H as [m5 d5 v' v5
                   | m5 d' v'' d5 v5 m' Hneq Hmu IH
                   | d5 v5].
    + simpl. rewrite Nat.eqb_refl. reflexivity.
    + simpl. destruct (Nat.eqb _ _) eqn:E.
      * apply Nat.eqb_eq in E. contradiction.
      * f_equal. exact IH.
    + simpl. reflexivity.
  - revert off val cm'.
    induction cm as [| rest IH d w]; intros off val cm' H; simpl in H.
    + subst. apply MemUpd_Fresh.
    + destruct (Nat.eq_dec off d) as [Heq | Hneq].
      * subst off.
        rewrite Nat.eqb_refl in H. simpl in H.
        subst. apply MemUpd_Hit.
      * assert (E : Nat.eqb off d = false) by (apply Nat.eqb_neq; exact Hneq).
        rewrite E in H. simpl in H.
        subst.
        apply MemUpd_Skip.
        -- exact Hneq.
        -- apply IH. reflexivity.
Qed.

Lemma CellLookup_fn_iff : forall mm bid cl,
  CellLookup mm bid cl <-> cellLookup_fn mm bid = Some cl.
Proof.
  intros mm bid cl. split.
  - intros H.
    induction H as [M5 b5 cell5 | M5 b' cell' b5 cell5 Hneq Hlk IH].
    + simpl. rewrite Nat.eqb_refl. reflexivity.
    + simpl. destruct (Nat.eqb _ _) eqn:E.
      * apply Nat.eqb_eq in E. contradiction.
      * exact IH.
  - revert bid cl.
    induction mm as [| rest IH b' c]; intros bid cl H; simpl in H.
    + discriminate.
    + destruct (Nat.eqb bid b') eqn:E.
      * apply Nat.eqb_eq in E.
        inversion H; subst.
        apply CellLk_Hit.
      * apply Nat.eqb_neq in E.
        apply CellLk_Skip.
        -- exact E.
        -- apply IH. exact H.
Qed.

Lemma CellUpdate_fn_iff : forall mm bid cl mm',
  CellUpdate mm bid cl mm' <-> cellUpdate_fn mm bid cl = Some mm'.
Proof.
  intros mm bid cl mm'. split.
  - intros H.
    induction H as [M5 b5 cell' cell5
                   | M5 b' cell'' b5 cell5 M' Hneq Hup IH].
    + simpl. rewrite Nat.eqb_refl. reflexivity.
    + simpl. destruct (Nat.eqb _ _) eqn:E.
      * apply Nat.eqb_eq in E. contradiction.
      * rewrite IH; reflexivity.
  - revert bid cl mm'.
    induction mm as [| rest IH b' c]; intros bid cl mm' H; simpl in H.
    + discriminate.
    + destruct (Nat.eqb bid b') eqn:E.
      * apply Nat.eqb_eq in E.
        inversion H; subst.
        apply CellUpd_Hit.
      * apply Nat.eqb_neq in E.
        destruct (cellUpdate_fn rest bid cl) as [m' |] eqn:E2.
        -- inversion H; subst.
           apply CellUpd_Skip.
           ++ exact E.
           ++ apply IH. exact E2.
        -- discriminate.
Qed.

Lemma NotInDomM_fn_iff : forall bid mm,
  NotInDomM bid mm <-> notInDomM_fn mm bid = true.
Proof.
  intros bid mm. split.
  - intros H.
    induction H as [b5 | b5 M5 b' cell5 Hneq Hnot IH].
    + reflexivity.
    + simpl.
      apply Nat.eqb_neq in Hneq.
      rewrite Hneq.
      simpl. exact IH.
  - induction mm as [| rest IH b' c]; intro H; simpl in H.
    + apply NInDomM_Empty.
    + apply Bool.andb_true_iff in H.
      destruct H as [H1 H2].
      apply Bool.negb_true_iff in H1.
      apply Nat.eqb_neq in H1.
      apply NInDomM_Skip.
      * exact H1.
      * apply IH. exact H2.
Qed.

Lemma AttrIn_fn_iff : forall a ats, AttrIn a ats <-> attrIn_fn a ats = true.
Proof.
  intros a ats. unfold attrIn_fn. split.
  - intros H.
    induction H as [a5 ats5 | a5 a' ats5 Hneq Hin IH].
    + simpl. destruct (eq_attr_dec a5 a5) as [E | Hn].
      * reflexivity.
      * exfalso. apply Hn. reflexivity.
    + simpl. destruct (eq_attr_dec _ _) as [E | Hn].
      * reflexivity.
      * exact IH.
  - induction ats as [| a' rest IH]; intro H; simpl in H.
    + discriminate.
    + revert H. destruct (eq_attr_dec a a') as [E | Hn]; intro H.
      * subst. apply AttrIn_Hit.
      * simpl in H. apply AttrIn_Skip.
        -- exact Hn.
        -- apply IH. exact H.
Qed.

Lemma AttrNotIn_fn_iff : forall a ats,
  AttrNotIn a ats <-> attrNotIn_fn a ats = true.
Proof.
  intros a ats. unfold attrNotIn_fn. split.
  - intros H.
    induction H as [a5 | a5 a' ats5 Hneq Hnot IH].
    + reflexivity.
    + simpl. destruct (eq_attr_dec _ _) as [E | Hn].
      * contradiction.
      * exact IH.
  - induction ats as [| a' rest IH]; intro H; simpl in H.
    + apply AttrNotIn_Empty.
    + revert H. destruct (eq_attr_dec a a') as [E | Hn]; intro H; simpl in H.
      * discriminate.
      * apply AttrNotIn_Skip.
        -- exact Hn.
        -- apply IH. exact H.
Qed.

Lemma TypeOK_fn_iff : forall val ty, TypeOK val ty <-> typeOK_fn val ty = true.
Proof.
  intros val ty. split.
  - intros H.
    destruct H; reflexivity.
  - intros H.
    destruct val as [z5|r5|bv5|cc5|b5 d5| |];
    destruct ty as [B5|B5|B5|B5];
    try (destruct B5);
    simpl in H;
    first [discriminate | constructor].
Qed.

Lemma LookupMeta_fn_iff : forall mm bid mt,
  LookupMeta mm bid mt <-> lookupMeta_fn mm bid = Some mt.
Proof.
  intros mm bid mt. split.
  - intros H.
    destruct H as [M5 b5 meta5 mem5 Hc].
    apply CellLookup_fn_iff in Hc.
    unfold lookupMeta_fn.
    rewrite Hc.
    reflexivity.
  - intros H.
    unfold lookupMeta_fn in H.
    revert H.
    destruct (cellLookup_fn mm bid) as [c |] eqn:E; intro H.
    + destruct c as [mt' mem5].
      inversion H; subst.
      eapply LkMeta_Lookup.
      apply CellLookup_fn_iff.
      exact E.
    + discriminate.
Qed.

Lemma LookupAttrs_fn_iff : forall mm bid ats,
  LookupAttrs mm bid ats <-> lookupAttrs_fn mm bid = Some ats.
Proof.
  intros mm bid ats. split.
  - intros H.
    destruct H as [M5 b5 ats5 kd bpl ty n mu mem5 Hc].
    apply CellLookup_fn_iff in Hc.
    unfold lookupAttrs_fn, lookupMeta_fn.
    rewrite Hc.
    reflexivity.
  - intros H.
    unfold lookupAttrs_fn in H.
    revert H.
    destruct (lookupMeta_fn mm bid) as [mt |] eqn:E; intro H.
    + destruct mt as [kd ats' bpl ty n mu].
      inversion H; subst.
      apply LookupMeta_fn_iff in E.
      inversion E; subst.
      eapply LkAttrs_Lookup.
      eassumption.
    + discriminate.
Qed.

Lemma LookupRank_fn_iff : forall mm bid rk,
  LookupRank mm bid rk <-> lookupRank_fn mm bid = Some rk.
Proof.
  intros mm bid rk. split.
  - intros H.
    destruct H as [? ? ? ? ? ? ? ? ? Hc].
    apply CellLookup_fn_iff in Hc.
    unfold lookupRank_fn, lookupMeta_fn.
    rewrite Hc.
    reflexivity.
  - intros H.
    unfold lookupRank_fn in H.
    revert H.
    destruct (lookupMeta_fn mm bid) as [mt |] eqn:E; intro H.
    + destruct mt as [kd ats bpl ty n mu].
      inversion H; subst.
      apply LookupMeta_fn_iff in E.
      inversion E; subst.
      eapply LkRank_Lookup.
      eassumption.
    + discriminate.
Qed.

Lemma LookupKind_fn_iff : forall mm bid kd,
  LookupKind mm bid kd <-> lookupKind_fn mm bid = Some kd.
Proof.
  intros mm bid kd. split.
  - intros H.
    destruct H as [? ? ? ? ? ? ? ? ? Hc].
    apply CellLookup_fn_iff in Hc.
    unfold lookupKind_fn, lookupMeta_fn.
    rewrite Hc.
    reflexivity.
  - intros H.
    unfold lookupKind_fn in H.
    revert H.
    destruct (lookupMeta_fn mm bid) as [mt |] eqn:E; intro H.
    + destruct mt as [kd' ats bpl ty n mu].
      inversion H; subst.
      apply LookupMeta_fn_iff in E.
      inversion E; subst.
      eapply LkKind_Lookup.
      eassumption.
    + discriminate.
Qed.

Lemma LookupTau_fn_iff : forall mm bid ty,
  LookupTau mm bid ty <-> lookupTau_fn mm bid = Some ty.
Proof.
  intros mm bid ty. split.
  - intros H.
    destruct H as [? ? ? ? ? ? ? ? ? Hc].
    apply CellLookup_fn_iff in Hc.
    unfold lookupTau_fn, lookupMeta_fn.
    rewrite Hc.
    reflexivity.
  - intros H.
    unfold lookupTau_fn in H.
    revert H.
    destruct (lookupMeta_fn mm bid) as [mt |] eqn:E; intro H.
    + destruct mt as [kd ats bpl ty' n mu].
      inversion H; subst.
      apply LookupMeta_fn_iff in E.
      inversion E; subst.
      eapply LkTau_Lookup.
      eassumption.
    + discriminate.
Qed.

(* --- load / store / pointers ------------------------------------------ *)

Arguments attrIn_fn : simpl never.
Arguments attrNotIn_fn : simpl never.
Arguments typeOK_fn : simpl never.

Lemma Load_fn_iff : forall mm loc val,
  Load mm loc val <-> load_fn mm loc = Ok val.
Proof.
  intros mm loc val. split.
  - intros H.
    destruct H as
      [ ? ? ? ? kd ats ? ? ? ? ? Hc Hk Hm Hv
      | ? ? ? kd ats ? ? ? ? ? Hc Hk Hp Hm
      | ? ? ? kd ats ? ? ? ? ? Hc Hk Ha Hm ].
    + apply CellLookup_fn_iff in Hc.
      apply MemLookup_fn_iff in Hm.
      unfold load_fn.
      try simpl.
      rewrite Hc.
      simpl.
      destruct kd; try (exfalso; apply Hk; reflexivity).
      all: (match type of Hv with ?x <> _ => destruct x end;
            try (exfalso; apply Hv; reflexivity);
            rewrite Hm; reflexivity).
    + apply CellLookup_fn_iff in Hc.
      apply AttrIn_fn_iff in Hp.
      apply MemLookup_fn_iff in Hm.
      unfold load_fn.
      try simpl.
      rewrite Hc.
      simpl.
      destruct kd; try (exfalso; apply Hk; reflexivity).
      all: (rewrite Hm, Hp; reflexivity).
    + apply CellLookup_fn_iff in Hc.
      apply AttrIn_fn_iff in Ha.
      apply MemLookup_fn_iff in Hm.
      unfold load_fn.
      try simpl.
      rewrite Hc.
      simpl.
      destruct kd; try (exfalso; apply Hk; reflexivity).
      all: (rewrite Hm, Ha; destruct (attrIn_fn attr_Pointer ats); reflexivity).
  - intros H.
    destruct loc as [bid off].
    unfold load_fn in H.
    try simpl in H.
    revert H.
    destruct (cellLookup_fn mm bid) as [cl |] eqn:E; intro H.
    + destruct cl as [mt cm].
      destruct mt as [kd ats bnds ty rk mu].
      simpl in H.
      destruct kd; try discriminate.
      all: (revert H;
            destruct (memLookup_fn cm off) as [w |] eqn:Em;
            [ | intro H; discriminate ]).
      all: (intro H; destruct w as [z5 | r5 | bv5 | cc5 | b5 d5 | | ]).
      all: try (simpl in H; inversion H; subst;
                eapply Load_Data;
                [ apply CellLookup_fn_iff; exact E
                | intro Habs; discriminate Habs
                | apply MemLookup_fn_iff; exact Em
                | intro Habs; discriminate Habs ]).
      all: (revert H;
            destruct (attrIn_fn attr_Pointer ats) eqn:Ep; intro H;
            [ simpl in H; inversion H; subst;
              eapply Load_PtrUndef;
              [ apply CellLookup_fn_iff; exact E
              | intro Habs; discriminate Habs
              | apply AttrIn_fn_iff; exact Ep
              | apply MemLookup_fn_iff; exact Em ]
            | revert H;
              destruct (attrIn_fn attr_Allocatable ats) eqn:Ea; intro H;
              [ simpl in H; inversion H; subst;
                eapply Load_AllocUndef;
                [ apply CellLookup_fn_iff; exact E
                | intro Habs; discriminate Habs
                | apply AttrIn_fn_iff; exact Ea
                | apply MemLookup_fn_iff; exact Em ]
              | discriminate ] ]).
    + simpl in H. discriminate.
Qed.

Lemma Store_fn_iff : forall mm loc val mm',
  Store mm loc val mm' <-> store_fn mm loc val = Ok mm'.
Proof.
  intros mm loc val mm'. split.
  - intros H.
    destruct H as [? ? ? ? ? kd ats ? ty ? mu ? ? Hc Hk Hp Hm Ht Hd Hu Hcu].
    apply CellLookup_fn_iff in Hc.
    apply AttrNotIn_fn_iff in Hp.
    unfold attrNotIn_fn in Hp.
    apply Bool.negb_true_iff in Hp.
    change (attrIn_fn attr_Parameter ats = false) in Hp.
    apply TypeOK_fn_iff in Ht.
    apply InDomMem_fn_iff in Hd.
    apply MemUpdate_fn_iff in Hu.
    apply CellUpdate_fn_iff in Hcu.
    subst mu.
    unfold store_fn.
    try simpl.
    rewrite Hc.
    simpl.
    destruct kd; try (exfalso; apply Hk; reflexivity).
    all: (rewrite Hp, Ht, Hd, Hu, Hcu; reflexivity).
    - intros H.
    destruct loc as [bid off].
    unfold store_fn in H.
    revert H.
    destruct (cellLookup_fn mm bid) as [cl |] eqn:E; intro H.
    + destruct cl as [mt cm].
      destruct mt as [kd ats bnds ty rk mu].
      simpl in H.
      destruct kd; try discriminate.
      all: (revert H;
            destruct (attrIn_fn attr_Parameter ats) eqn:Ep;
            intro H; simpl in H;
            [ discriminate | ]).
      all: (destruct mu; simpl in H; [ | discriminate ]).
      all: (revert H;
            destruct (typeOK_fn val ty) eqn:Et;
            intro H; simpl in H;
            [ | discriminate ]).
      all: (revert H;
            destruct (inDomMem_fn cm off) eqn:Ed;
            intro H; simpl in H;
            [ | discriminate ]).
      all: (revert H;
            match goal with
            | |- context [cellUpdate_fn ?a ?b ?c] =>
                destruct (cellUpdate_fn a b c) as [m2 |] eqn:Ec
            end;
            intro H; simpl in H;
            [ inversion H; subst;
              eapply Store_Store;
              [ apply CellLookup_fn_iff; exact E
              | intro Habs; discriminate Habs
              | apply AttrNotIn_fn_iff; unfold attrNotIn_fn;
                unfold attrIn_fn in Ep; rewrite Ep; reflexivity
              | reflexivity
              | apply TypeOK_fn_iff; exact Et
              | apply InDomMem_fn_iff; exact Ed
              | apply MemUpdate_fn_iff; reflexivity
              | apply CellUpdate_fn_iff; exact Ec ]
            | discriminate ]).
    + simpl in H. discriminate.
Qed.

Lemma ResolveLoc_fn_iff : forall mm loc loc',
  ResolveLoc mm loc loc' <-> resolveLoc_fn mm loc = Ok loc'.
Proof.
  intros mm loc loc'. split.
  - intros H.
    destruct H as
      [ ? ? ? ? ats ? ? ? ? ? Hc Hp Ha
      | ? ? ? ? ? ? ats ? ? ? ? ? Hc Hp Hm
      | ? ? ? ? ? ? ats ? ? ? ? ? Hc Ha Hm ].
    + apply CellLookup_fn_iff in Hc.
      apply AttrNotIn_fn_iff in Hp.
      apply AttrNotIn_fn_iff in Ha.
      unfold attrNotIn_fn in Hp, Ha.
      apply Bool.negb_true_iff in Hp.
      apply Bool.negb_true_iff in Ha.
      change (attrIn_fn attr_Pointer ats = false) in Hp.
      change (attrIn_fn attr_Allocatable ats = false) in Ha.
      unfold resolveLoc_fn.
      try simpl.
      rewrite Hc.
      simpl.
      rewrite Hp, Ha.
      reflexivity.
    + apply CellLookup_fn_iff in Hc.
      apply AttrIn_fn_iff in Hp.
      apply MemLookup_fn_iff in Hm.
      unfold resolveLoc_fn.
      try simpl.
      rewrite Hc.
      simpl.
      rewrite Hp, Hm.
      reflexivity.
    + apply CellLookup_fn_iff in Hc.
      apply AttrIn_fn_iff in Ha.
      apply MemLookup_fn_iff in Hm.
      unfold resolveLoc_fn.
      try simpl.
      rewrite Hc.
      simpl.
      rewrite Ha, Hm.
      destruct (attrIn_fn attr_Pointer ats); reflexivity.
  - intros H.
    destruct loc as [bid off].
    unfold resolveLoc_fn in H.
    revert H.
    destruct (cellLookup_fn mm bid) as [cl |] eqn:E; intro H.
    + destruct cl as [mt cm].
      destruct mt as [kd ats bnds ty rk mu].
      simpl in H.
      revert H.
      destruct (attrIn_fn attr_Pointer ats) eqn:Ep; intro H; simpl in H.
      * revert H.
        destruct (memLookup_fn cm off) as [w |] eqn:Em; intro H;
          [ | discriminate ].
        destruct w as [z5 | r5 | bv5 | cc5 | b5 d5 | | ];
          simpl in H; try discriminate.
        inversion H; subst.
        eapply Res_Pointer.
        -- apply CellLookup_fn_iff; exact E.
        -- apply AttrIn_fn_iff; exact Ep.
        -- apply MemLookup_fn_iff; exact Em.
      * revert H.
        destruct (attrIn_fn attr_Allocatable ats) eqn:Ea; intro H; simpl in H.
        -- revert H.
           destruct (memLookup_fn cm off) as [w |] eqn:Em; intro H;
             [ | discriminate ].
           destruct w as [z5 | r5 | bv5 | cc5 | b5 d5 | | ];
             simpl in H; try discriminate.
           inversion H; subst.
           eapply Res_Allocatable.
           ++ apply CellLookup_fn_iff; exact E.
           ++ apply AttrIn_fn_iff; exact Ea.
           ++ apply MemLookup_fn_iff; exact Em.
        -- inversion H; subst.
           eapply Res_Direct.
           ++ apply CellLookup_fn_iff; exact E.
           ++ apply AttrNotIn_fn_iff; unfold attrNotIn_fn;
              unfold attrIn_fn in Ep; rewrite Ep; reflexivity.
           ++ apply AttrNotIn_fn_iff; unfold attrNotIn_fn;
              unfold attrIn_fn in Ea; rewrite Ea; reflexivity.
    + simpl in H. discriminate.
Qed.

Lemma Assocval_fn_iff : forall mm loc val,
  Assocval mm loc val <-> assocval_fn mm loc = Ok val.
Proof.
  intros mm loc val. split.
  - intros H.
    destruct H as
      [ ? ? ? ? ats ? ? ? ? ? Hc Ht Hna Hnp
      | ? ? ? ? ? ? ats ? ? ? ? ? Hc Hp Hm
      | ? ? ? ? ats ? ? ? ? ? Hc Hp Hm
      | ? ? ? ? ats ? ? ? ? ? Hc Hp Hm
      | ? ? ? ? ? ? ats ? ? ? ? ? Hc Ha Ht Hm ].
        + apply CellLookup_fn_iff in Hc.
      apply AttrIn_fn_iff in Ht.
      apply AttrNotIn_fn_iff in Hna.
      apply AttrNotIn_fn_iff in Hnp.
      unfold attrNotIn_fn in Hnp.
      apply Bool.negb_true_iff in Hnp.
      change (attrIn_fn attr_Pointer ats = false) in Hnp.
      unfold assocval_fn.
      try simpl.
      rewrite Hc.
      simpl.
      rewrite Hnp, Ht, Hna.
      reflexivity.
    + apply CellLookup_fn_iff in Hc.
      apply AttrIn_fn_iff in Hp.
      apply MemLookup_fn_iff in Hm.
      unfold assocval_fn.
      try simpl.
      rewrite Hc.
      simpl.
      rewrite Hp, Hm.
      reflexivity.
    + apply CellLookup_fn_iff in Hc.
      apply AttrIn_fn_iff in Hp.
      apply MemLookup_fn_iff in Hm.
      unfold assocval_fn.
      try simpl.
      rewrite Hc.
      simpl.
      rewrite Hp, Hm.
      reflexivity.
    + apply CellLookup_fn_iff in Hc.
      apply AttrIn_fn_iff in Hp.
      apply MemLookup_fn_iff in Hm.
      unfold assocval_fn.
      try simpl.
      rewrite Hc.
      simpl.
      rewrite Hp, Hm.
      reflexivity.
    + apply CellLookup_fn_iff in Hc.
      apply AttrIn_fn_iff in Ha.
      apply AttrIn_fn_iff in Ht.
      apply MemLookup_fn_iff in Hm.
      assert (Hn : attrNotIn_fn attr_Allocatable ats = false).
      { unfold attrNotIn_fn. unfold attrIn_fn in Ha. rewrite Ha. reflexivity. }
      unfold assocval_fn.
      try simpl.
      rewrite Hc.
      simpl.
      rewrite Hm, Ha, Ht, Hn.
      destruct (attrIn_fn attr_Pointer ats); reflexivity.
  - intros H.
    destruct loc as [bid off].
    unfold assocval_fn in H.
    revert H.
    destruct (cellLookup_fn mm bid) as [cl |] eqn:E; intro H.
    + destruct cl as [mt cm].
      destruct mt as [kd ats bnds ty rk mu].
      simpl in H.
      revert H.
      destruct (attrIn_fn attr_Pointer ats) eqn:Ep; intro H; simpl in H.
      * revert H.
        destruct (memLookup_fn cm off) as [w |] eqn:Em; intro H;
          [ | discriminate ].
        destruct w as [z5 | r5 | bv5 | cc5 | b5 d5 | | ];
          simpl in H; try discriminate.
        -- inversion H; subst.
           eapply Assoc_PtrRef.
           ++ apply CellLookup_fn_iff; exact E.
           ++ apply AttrIn_fn_iff; exact Ep.
           ++ apply MemLookup_fn_iff; exact Em.
        -- inversion H; subst.
           eapply Assoc_PtrNull.
           ++ apply CellLookup_fn_iff; exact E.
           ++ apply AttrIn_fn_iff; exact Ep.
           ++ apply MemLookup_fn_iff; exact Em.
        -- inversion H; subst.
           eapply Assoc_PtrUndef.
           ++ apply CellLookup_fn_iff; exact E.
           ++ apply AttrIn_fn_iff; exact Ep.
           ++ apply MemLookup_fn_iff; exact Em.
      * unfold attrNotIn_fn, attrIn_fn in H.
        revert H.
        destruct (attrInb attr_Target ats) eqn:Et;
        destruct (attrInb attr_Allocatable ats) eqn:Ea;
        intro H; simpl in H.
        -- revert H.
           destruct (memLookup_fn cm off) as [w |] eqn:Em; intro H;
             [ | discriminate ].
           destruct w as [z5 | r5 | bv5 | cc5 | b5 d5 | | ];
             simpl in H; try discriminate.
           inversion H; subst.
           eapply Assoc_AllocTarget.
           ++ apply CellLookup_fn_iff; exact E.
           ++ apply AttrIn_fn_iff; unfold attrIn_fn; exact Ea.
           ++ apply AttrIn_fn_iff; unfold attrIn_fn; exact Et.
           ++ apply MemLookup_fn_iff; exact Em.
        -- inversion H; subst.
           eapply Assoc_Target.
           ++ apply CellLookup_fn_iff; exact E.
           ++ apply AttrIn_fn_iff; unfold attrIn_fn; exact Et.
           ++ apply AttrNotIn_fn_iff; unfold attrNotIn_fn; rewrite Ea;
              reflexivity.
           ++ apply AttrNotIn_fn_iff; unfold attrNotIn_fn;
              unfold attrIn_fn in Ep; rewrite Ep; reflexivity.
        -- discriminate.
        -- discriminate.
    + simpl in H. discriminate.
Qed.

(* --- allocation / metadata -------------------------------------------- *)

Lemma Dealloc_fn_iff : forall mm bid mm',
  Dealloc mm bid mm' <-> dealloc_fn mm bid = Ok mm'.
Proof.
  intros mm bid mm'. split.
  - intros H.
    destruct H as [? ? ? kd ats bnds ty rk mu cm Hc Hk Hcu].
    apply CellLookup_fn_iff in Hc.
    apply CellUpdate_fn_iff in Hcu.
    unfold dealloc_fn.
    rewrite Hc.
    try simpl.
    destruct kd; try (exfalso; apply Hk; reflexivity).
    all: (try simpl; rewrite Hcu; try reflexivity).
  - intros H.
    unfold dealloc_fn in H.
    revert H.
    destruct (cellLookup_fn mm bid) as [cl |] eqn:E; intro H.
    + destruct cl as [mt cm].
      destruct mt as [kd ats bnds ty rk mu].
      simpl in H.
      destruct kd; try discriminate.
      all: (revert H;
            destruct (cellUpdate_fn mm bid
                        (cell_Cell (meta_Meta kind_Freed ats bnds ty rk mu) cm))
              as [m2 |] eqn:Ec;
            intro H; simpl in H;
            [ inversion H; subst;
              eapply Dealloc_Dealloc;
              [ apply CellLookup_fn_iff; exact E
              | intro Habs; discriminate Habs
              | apply CellUpdate_fn_iff; exact Ec ]
            | discriminate ]).
    + simpl in H. discriminate.
Qed.

Lemma SetMut_fn_iff : forall mm bid mu mm',
  SetMut mm bid mu mm' <-> setMut_fn mm bid mu = Ok mm'.
Proof.
  intros mm bid mu mm'. split.
  - intros H.
    destruct H as [? ? ? ? kd ats bnds ty rk mu0 cm Hc Hcu].
    apply CellLookup_fn_iff in Hc.
    apply CellUpdate_fn_iff in Hcu.
    unfold setMut_fn.
    rewrite Hc.
    simpl.
    rewrite Hcu.
    try reflexivity.
  - intros H.
    unfold setMut_fn in H.
    revert H.
    destruct (cellLookup_fn mm bid) as [cl |] eqn:E; intro H.
    + destruct cl as [mt cm].
      destruct mt as [kd ats bnds ty rk mu0].
      simpl in H.
      revert H.
      destruct (cellUpdate_fn mm bid
                  (cell_Cell (meta_Meta kd ats bnds ty rk mu) cm))
        as [m2 |] eqn:Ec;
      intro H; simpl in H;
      [ inversion H; subst;
        eapply SetMut_Set;
        [ apply CellLookup_fn_iff; exact E
        | apply CellUpdate_fn_iff; exact Ec ]
      | discriminate ].
    + simpl in H. discriminate.
Qed.

Lemma SetAttrs_fn_iff : forall mm bid ats mm',
  SetAttrs mm bid ats mm' <-> setAttrs_fn mm bid ats = Ok mm'.
Proof.
  intros mm bid ats mm'. split.
  - intros H.
    destruct H as [? ? ? ? kd ats0 bnds ty rk mu cm Hc Hcu].
    apply CellLookup_fn_iff in Hc.
    apply CellUpdate_fn_iff in Hcu.
    unfold setAttrs_fn.
    rewrite Hc.
    simpl.
    rewrite Hcu.
    try reflexivity.
  - intros H.
    unfold setAttrs_fn in H.
    revert H.
    destruct (cellLookup_fn mm bid) as [cl |] eqn:E; intro H.
    + destruct cl as [mt cm].
      destruct mt as [kd ats0 bnds ty rk mu].
      simpl in H.
      revert H.
      destruct (cellUpdate_fn mm bid
                  (cell_Cell (meta_Meta kd ats bnds ty rk mu) cm))
        as [m2 |] eqn:Ec;
      intro H; simpl in H;
      [ inversion H; subst;
        eapply SetAttrs_Set;
        [ apply CellLookup_fn_iff; exact E
        | apply CellUpdate_fn_iff; exact Ec ]
      | discriminate ].
    + simpl in H. discriminate.
Qed.

(* no Ott relation for rank update (InitD_PointerArr / InitD_AllocArray inline it) *)
Lemma setRank_fn_spec : forall mm bid rk mm',
  setRank_fn mm bid rk = Ok mm' <->
  exists kd ats bnds ty rk0 mu cm,
    CellLookup mm bid (cell_Cell (meta_Meta kd ats bnds ty rk0 mu) cm) /\
    CellUpdate mm bid (cell_Cell (meta_Meta kd ats bnds ty rk mu) cm) mm'.
Proof.
  intros mm bid rk mm'. split.
  - intros H.
    unfold setRank_fn in H.
    revert H.
    destruct (cellLookup_fn mm bid) as [cl |] eqn:E; intro H.
    + destruct cl as [mt cm].
      destruct mt as [kd ats bnds ty rk0 mu].
      simpl in H.
      revert H.
      destruct (cellUpdate_fn mm bid
                  (cell_Cell (meta_Meta kd ats bnds ty rk mu) cm))
        as [m2 |] eqn:Ec;
      intro H; simpl in H;
      [ inversion H; subst;
        exists kd, ats, bnds, ty, rk0, mu, cm;
        split;
        [ apply CellLookup_fn_iff; exact E
        | apply CellUpdate_fn_iff; exact Ec ]
      | discriminate ].
    + simpl in H. discriminate.
  - intros [kd [ats [bnds [ty [rk0 [mu [cm [Hc Hcu]]]]]]]].
    apply CellLookup_fn_iff in Hc.
    apply CellUpdate_fn_iff in Hcu.
    unfold setRank_fn.
    rewrite Hc.
    simpl.
    rewrite Hcu.
    try reflexivity.
Qed.

Lemma RestrictTgt_fn_iff : forall ats ats',
  RestrictTgt ats ats' <-> restrictTarget_fn ats = ats'.
Proof.
  intros ats ats'. split.
  - intros H.
    destruct H as [? Hin | ? Hnot].
    + apply AttrIn_fn_iff in Hin.
      unfold restrictTarget_fn.
      rewrite Hin.
      try reflexivity.
    + apply AttrNotIn_fn_iff in Hnot.
      unfold attrNotIn_fn in Hnot.
      apply Bool.negb_true_iff in Hnot.
      unfold restrictTarget_fn.
      unfold attrIn_fn.
      rewrite Hnot.
      try reflexivity.
  - intros H.
    unfold restrictTarget_fn in H.
    revert H.
    destruct (attrIn_fn attr_Target ats) eqn:Et; intro H; simpl in H; subst ats'.
    + apply RstTgt_Keep.
      apply AttrIn_fn_iff.
      exact Et.
    + apply RstTgt_Drop.
      apply AttrNotIn_fn_iff.
      unfold attrNotIn_fn.
      unfold attrIn_fn in Et.
      rewrite Et.
      reflexivity.
Qed.

Lemma Lock_fn_iff : forall mm bid mm',
  Lock mm bid mm' <-> lock_fn mm bid = Ok mm'.
Proof.
  intros mm bid mm'. split.
  - intros H.
    destruct H as [? ? ? mu Hm Hs].
    subst mu.
    unfold lock_fn.
    apply SetMut_fn_iff.
    exact Hs.
  - intros H.
    unfold lock_fn in H.
    apply SetMut_fn_iff in H.
    eapply Lock_Lock.
    + reflexivity.
    + exact H.
Qed.

Lemma BplRank_fn_iff : forall bnds rk, BplRank bnds rk <-> bplRank_fn bnds = rk.
Proof.
  intros bnds rk. split.
  - intros H.
    induction H as [n5 Hn | pr bpl5 n5 n' Hr IH Hn].
    + subst. reflexivity.
    + subst. simpl. reflexivity.
  - revert rk.
    induction bnds as [| pr rest IH]; intros rk H; simpl in H.
    + subst. apply BplRk_Nil. reflexivity.
    + subst.
      apply (BplRk_Cons pr rest (Nat.succ (bplRank_fn rest)) (bplRank_fn rest)).
      * apply IH. reflexivity.
      * reflexivity.
Qed.

Lemma UndefSlots_fn_iff : forall count cm,
  UndefSlots count cm <-> undefMem count = cm.
Proof.
  intros count cm. split.
  - intros H.
    induction H as [n5 Hn | n5 mem5 n' Hn Hu IH].
    + rewrite Hn. reflexivity.
    + rewrite Hn. simpl. rewrite IH; reflexivity.
  - revert cm.
    induction count as [| k IH]; intros cm H; simpl in H.
    + subst cm. apply USlots_Nil. reflexivity.
    + subst cm.
      apply USlots_Cons.
      * reflexivity.
      * apply IH. reflexivity.
Qed.

Lemma AllocScalar_fn_iff : forall mm kd ats ty mu mm' bid,
  AllocScalar mm kd ats ty mu mm' bid <->
  allocScalar_fn mm kd ats ty mu = (mm', bid).
Proof.
  intros mm kd ats ty mu mm' bid. split.
  - intros H.
    destruct H as [? ? ? ? ? ? ? ? Hb Hd Hn].
    subst.
    unfold allocScalar_fn.
    reflexivity.
  - intros H.
    unfold allocScalar_fn in H.
    try cbv zeta in H.
    injection H as H1 H2.
    subst mm'. subst bid.
    apply (AlSclr_Fresh mm kd ats ty mu (freshBlock mm) 0 0); reflexivity.
Qed.

Axiom bplSize_spec : forall bnds, bplSize bnds = bplSize_fn bnds.

Lemma Alloc_fn_iff : forall mm kd bnds base mm' bid,
  Alloc mm kd bnds base mm' bid <-> alloc_fn mm kd bnds base = (mm', bid).
Proof.
  intros mm kd bnds base mm' bid. split.
  - intros H.
    destruct H as [? ? ? ? ? ? ? ? Hb Hr Hs Hu].
    apply BplRank_fn_iff in Hr.
    apply UndefSlots_fn_iff in Hu.
    rewrite bplSize_spec in Hs.
    subst.
    unfold alloc_fn.
    reflexivity.
  - intros H.
    unfold alloc_fn in H.
    try cbv zeta in H.
    injection H as H1 H2.
    subst mm'. subst bid.
    apply (Alloc_Fresh mm kd bnds base (freshBlock mm) (bplRank_fn bnds)
             (undefMem (bplSize_fn bnds)) (bplSize_fn bnds)).
    + reflexivity.
    + apply BplRank_fn_iff. reflexivity.
    + apply bplSize_spec.
    + apply UndefSlots_fn_iff. reflexivity.
Qed.

(* --- sealed-block map -------------------------------------------------- *)

Lemma NotInS_fn_iff : forall bid sm, NotInS bid sm <-> notInS_fn sm bid = true.
Proof.
  intros bid sm. split.
  - intros H.
    induction H as [b5 | b5 S5 b' mut5 Hneq Hnot IH].
    + reflexivity.
    + simpl.
      apply Nat.eqb_neq in Hneq.
      rewrite Hneq.
      simpl. exact IH.
  - induction sm as [| rest IH b' mu]; intro H; simpl in H.
    + apply NInS_Empty.
    + apply Bool.andb_true_iff in H.
      destruct H as [H1 H2].
      apply Bool.negb_true_iff in H1.
      apply Nat.eqb_neq in H1.
      apply NInS_Skip.
      * exact H1.
      * apply IH. exact H2.
Qed.

Lemma LookupS_fn_iff : forall sm bid mu,
  LookupS sm bid mu <-> lookupS_fn sm bid = Some mu.
Proof.
  intros sm bid mu. split.
  - intros H.
    induction H as [S5 b5 mut5 | S5 b' mut' b5 mut5 Hneq Hlk IH].
    + simpl. rewrite Nat.eqb_refl. reflexivity.
    + simpl. destruct (Nat.eqb _ _) eqn:E.
      * apply Nat.eqb_eq in E. contradiction.
      * exact IH.
  - revert bid mu.
    induction sm as [| rest IH b' mu']; intros bid mu H; simpl in H.
    + discriminate.
    + destruct (Nat.eqb bid b') eqn:E.
      * apply Nat.eqb_eq in E.
        inversion H; subst.
        apply LkS_Hit.
      * apply Nat.eqb_neq in E.
        apply LkS_Skip.
        -- exact E.
        -- apply IH. exact H.
Qed.

Lemma lookupS_notInS : forall sm bid mu,
  lookupS_fn sm bid = Some mu -> notInS_fn sm bid = false.
Proof.
  induction sm as [| rest IH b' mu']; intros bid mu H; simpl in H.
  - discriminate.
  - simpl. revert H.
    destruct (Nat.eqb bid b') eqn:E; intro H; simpl in H.
    + reflexivity.
    + exact (IH bid mu H).
Qed.

Lemma notInS_false_lookup : forall sm bid,
  notInS_fn sm bid = false -> exists mu, lookupS_fn sm bid = Some mu.
Proof.
  induction sm as [| rest IH b' mu']; intros bid H; simpl in H.
  - discriminate.
  - simpl. revert H.
    destruct (Nat.eqb bid b') eqn:E; intro H; simpl in H.
    + exists mu'. reflexivity.
    + destruct (IH bid H) as [mu Hm].
      exists mu. exact Hm.
Qed.

Arguments lock_fn : simpl never.

Lemma LockIn_fn_iff : forall sm mm bid sm' mm',
  LockIn sm mm bid sm' mm' <-> lockIn_fn sm mm bid = Ok (sm', mm').
Proof.
  intros sm mm bid sm' mm'. split.
  - intros H.
    destruct H as
      [ ? ? ? ? ? ? ? ? ? ? ? Hn Hc Hl
      | ? ? ? ? ? Hs Hl ].
    + apply NotInS_fn_iff in Hn.
      apply CellLookup_fn_iff in Hc.
      apply Lock_fn_iff in Hl.
      unfold lockIn_fn.
      rewrite Hl; simpl; rewrite Hn; simpl; rewrite Hc; reflexivity.
    + apply LookupS_fn_iff in Hs.
      apply lookupS_notInS in Hs.
      apply Lock_fn_iff in Hl.
      unfold lockIn_fn.
      rewrite Hl; simpl; rewrite Hs; simpl; reflexivity.
  - intros H.
    unfold lockIn_fn in H.
    revert H.
    destruct (lock_fn mm bid) as [m1 | e out] eqn:El; intro H; simpl in H.
    + revert H.
      destruct (notInS_fn sm bid) eqn:En; intro H; simpl in H.
      * revert H.
        destruct (cellLookup_fn mm bid) as [cl |] eqn:Ec; intro H; simpl in H.
        -- destruct cl as [mt cm].
           destruct mt as [kd ats bnds ty rk mu].
           simpl in H.
           inversion H; subst.
           eapply LockIn_Fresh.
           ++ apply NotInS_fn_iff. exact En.
           ++ apply CellLookup_fn_iff. exact Ec.
           ++ apply Lock_fn_iff. exact El.
        -- discriminate.
      * destruct (notInS_false_lookup sm bid En) as [mu Hm].
        inversion H; subst.
        eapply LockIn_Repeat.
        -- apply LookupS_fn_iff. exact Hm.
        -- apply Lock_fn_iff. exact El.
    + discriminate.
Qed.

Arguments setMut_fn : simpl never.

Lemma UnlockAll_fn_iff : forall sm mm mm',
  UnlockAll sm mm mm' <-> unlockAll_fn sm mm = Ok mm'.
Proof.
  intros sm mm mm'. split.
  - intros H.
    induction H as [M5 | S5 b5 mut5 M_5 M' M1 Hs Hu IH].
    + reflexivity.
    + apply SetMut_fn_iff in Hs.
      simpl; rewrite Hs; simpl; exact IH.
  - revert mm mm'.
    induction sm as [| rest IH b' mu]; intros mm mm' H; simpl in H.
    + inversion H; subst.
      apply UnlAll_Empty.
    + revert H.
      destruct (setMut_fn mm b' mu) as [m1 | e out] eqn:Es; intro H; simpl in H.
      * apply (UnlAll_Cons rest b' mu mm mm' m1).
        -- apply SetMut_fn_iff. exact Es.
        -- apply IH. exact H.
      * discriminate.
Qed.

(* --- vlists, traces, arrays ------------------------------------------- *)

Lemma UndefVals_fn_iff : forall count vl,
  UndefVals count vl <-> undefVals_fn count = vl.
Proof.
  intros count vl. split.
  - intros H.
    induction H as [n5 Hn | n5 vlist5 n' Hn Hu IH].
    + rewrite Hn; reflexivity.
    + rewrite Hn; simpl; rewrite IH; reflexivity.
  - revert vl.
    induction count as [| k IH]; intros vl H; simpl in H.
    + subst vl.
      apply UVals_Nil.
      reflexivity.
    + subst vl.
      apply (UVals_Cons (Nat.succ k) (undefVals_fn k) k).
      * reflexivity.
      * apply IH. reflexivity.
Qed.

Lemma VlistLen_fn_iff : forall vl len, VlistLen vl len <-> vlistLen_fn vl = len.
Proof.
  intros vl len. split.
  - intros H.
    induction H as [n5 Hn | v5 vlist5 n5 n' Hl IH Hn].
    + rewrite Hn; reflexivity.
    + rewrite Hn; simpl; rewrite IH; reflexivity.
  - revert len.
    induction vl as [| v' rest IH]; intros len H; simpl in H.
    + subst len.
      apply VlLen_Nil.
      reflexivity.
    + subst len.
      apply (VlLen_Cons v' rest (Nat.succ (vlistLen_fn rest)) (vlistLen_fn rest)).
      * apply IH. reflexivity.
      * reflexivity.
Qed.

Lemma VlistTrace_fn_iff : forall vl out,
  VlistTrace vl out <-> vlistToTrace_fn vl = out.
Proof.
  intros vl out. split.
  - intros H.
    induction H as [| v5 vlist5 o5 Ht IH].
    + reflexivity.
    + simpl; rewrite IH; reflexivity.
  - revert out.
    induction vl as [| v' rest IH]; intros out H; simpl in H.
    + subst out.
      apply VlTr_Nil.
    + subst out.
      apply VlTr_Cons.
      apply IH. reflexivity.
Qed.

Lemma OAppend_fn_iff : forall o1 o2 o3,
  OAppend o1 o2 o3 <-> oappend_fn o1 o2 = o3.
Proof.
  intros o1 o2 o3. split.
  - intros H.
    induction H as [o5 | v5 o5 o' o'' Ho IH].
    + reflexivity.
    + simpl; rewrite IH; reflexivity.
  - revert o3.
    induction o1 as [| v' rest IH]; intros o3 H; simpl in H.
    + subst o3.
      apply OApp_Nil.
    + subst o3.
      apply OApp_Cons.
      apply IH. reflexivity.
Qed.

Arguments Nat.ltb : simpl never.
Arguments Nat.leb : simpl never.
Arguments load_fn : simpl never.
Arguments store_fn : simpl never.
Arguments lookupRank_fn : simpl never.
Arguments lookupMeta_fn : simpl never.
Arguments arrayLoad_fn : simpl never.

Lemma ge1_facts : forall n, n >= 1 ->
  Nat.eqb n 0 = false /\ Nat.leb 1 n = true /\ Nat.ltb n 1 = false.
Proof.
  intros n Hge.
  destruct n as [| k].
  - exfalso. first [ exact (Nat.nle_succ_0 _ Hge) | inversion Hge ].
  - split; [ reflexivity | split; reflexivity ].
Qed.

Lemma ltb1_false_ge : forall n, Nat.ltb n 1 = false -> n >= 1.
Proof.
  intros n H.
  destruct n as [| k].
  - discriminate H.
  - unfold ge. apply le_n_S. apply Nat.le_0_l.
Qed.

Lemma lookupRank_meta : forall mm bid rk kd ats bnds ty rk0 mu,
  lookupRank_fn mm bid = Some rk ->
  lookupMeta_fn mm bid = Some (meta_Meta kd ats bnds ty rk0 mu) ->
  rk0 = rk.
Proof.
  intros mm bid rk kd ats bnds ty rk0 mu Hr Hm.
  unfold lookupRank_fn in Hr.
  rewrite Hm in Hr.
  simpl in Hr.
  injection Hr as Hrk.
  exact Hrk.
Qed.

Lemma Arraystore_fn_iff : forall mm bid off vl mm',
  Arraystore mm bid off vl mm' <-> arrayStore_fn mm bid off vl = Ok mm'.
Proof.
  intros mm bid off vl mm'. split.
  - intros H.
    induction H as [M5 b5 delta5
                   | M_5 b5 delta5 v5 vlist5 M' M1 delta' Hs Hd Ha IH].
    + reflexivity.
    + apply Store_fn_iff in Hs.
      subst delta'.
      simpl.
      rewrite Hs; simpl; exact IH.
  - revert mm off mm'.
    induction vl as [| val rest IH]; intros mm off mm' H; simpl in H.
    + inversion H; subst.
      apply ArrSt_Nil.
    + revert H.
      destruct (store_fn mm (ell_Loc bid off) val) as [m1 | er out] eqn:Es;
        intro H; simpl in H;
        [ | discriminate ].
      apply (ArrSt_Cons mm bid off val rest mm' m1 (Nat.succ off)).
      * apply Store_fn_iff. exact Es.
      * reflexivity.
      * apply IH. exact H.
Qed.

Lemma LoadRange_fn_iff : forall mm bid off count vl,
  LoadRange mm bid off count vl <-> loadRange_fn mm bid off count = Ok vl.
Proof.
  intros mm bid off count vl. split.
  - intros H.
    induction H as [M5 b5 delta5 n5 Hn
                   | M5 b5 delta5 n5 v5 vlist5 n' delta' Hn Hl Hd Hr IH].
    + subst n5. reflexivity.
    + apply Load_fn_iff in Hl.
      subst n5; subst delta'.
      simpl.
      rewrite Hl; simpl; rewrite IH; reflexivity.
  - revert off vl.
    induction count as [| k IH]; intros off vl H; simpl in H.
    + inversion H; subst.
      apply LdRg_Nil.
      reflexivity.
    + revert H.
      destruct (load_fn mm (ell_Loc bid off)) as [val | er out] eqn:El;
        intro H; simpl in H;
        [ | discriminate ].
      revert H.
      destruct (loadRange_fn mm bid (Nat.succ off) k) as [rest | er out] eqn:Er;
        intro H; simpl in H;
        [ | discriminate ].
      inversion H; subst.
      apply (LdRg_Cons mm bid off (Nat.succ k) val rest k (Nat.succ off)).
      * reflexivity.
      * apply Load_fn_iff. exact El.
      * reflexivity.
      * apply IH. exact Er.
Qed.

Lemma ArrayLoad_fn_iff : forall mm loc vl,
  ArrayLoad mm loc vl <-> arrayLoad_fn mm loc = Ok vl.
Proof.
  intros mm loc vl. split.
  - intros H.
    destruct H as [? b5 delta5 ? n5 kd ats bnds ty mu n' Hd Hr Hge Hm Hs Hlr].
    apply LookupRank_fn_iff in Hr.
    apply LookupMeta_fn_iff in Hm.
    rewrite bplSize_spec in Hs.
    subst delta5.
    subst n'.
    apply LoadRange_fn_iff in Hlr.
    destruct (ge1_facts n5 Hge) as [_ [_ Hlt]].
    unfold arrayLoad_fn.
    simpl.
    rewrite Hr; simpl; rewrite Hlt; simpl; rewrite Hm; simpl; exact Hlr.
  - intros H.
    destruct loc as [bid off].
    unfold arrayLoad_fn in H.
    simpl in H.
    revert H.
    destruct (Nat.eqb off 0) eqn:Eo; intro H; simpl in H;
      [ | discriminate ].
    revert H.
    destruct (lookupRank_fn mm bid) as [rk |] eqn:Er; intro H; simpl in H;
      [ | discriminate ].
    revert H.
    destruct (Nat.ltb rk 1) eqn:Elt; intro H; simpl in H;
      [ discriminate | ].
    revert H.
    destruct (lookupMeta_fn mm bid) as [mt |] eqn:Em; intro H; simpl in H;
      [ | discriminate ].
    destruct mt as [kd ats bnds ty rk0 mu].
    simpl in H.
    pose proof (lookupRank_meta _ _ _ _ _ _ _ _ _ Er Em) as Hrk.
    subst rk0.
    apply Nat.eqb_eq in Eo.
    subst off.
    apply (ArrLd_Load mm bid 0 vl rk kd ats bnds ty mu (bplSize_fn bnds)).
    + reflexivity.
    + apply LookupRank_fn_iff. exact Er.
    + apply ltb1_false_ge. exact Elt.
    + apply LookupMeta_fn_iff. exact Em.
    + apply bplSize_spec.
    + apply LoadRange_fn_iff. exact H.
Qed.

Lemma CopyOut_fn_iff : forall mm src dst mm',
  CopyOut mm src dst mm' <-> copyOut_fn mm src dst = Ok mm'.
Proof.
  intros mm src dst mm'. split.
  - intros H.
    destruct H as
      [ ? b5 delta5 b' delta' ? n5 n' v5 Hr1 Hn5 Hr2 Hn' Hl Hs
      | ? b5 delta5 b' delta' ? n5 kd ats bnds ty mu kd' ats' bnds' ty' mu' n1 vl
        Hr1 Hge Hr2 Hm1 Hm2 Hs1 Hs2 Hd1 Hd2 Hal Has ].
    + apply LookupRank_fn_iff in Hr1.
      apply LookupRank_fn_iff in Hr2.
      apply Load_fn_iff in Hl.
      apply Store_fn_iff in Hs.
      subst n5; subst n'.
      unfold copyOut_fn.
      simpl.
      rewrite Hr1; simpl; rewrite Hr2; simpl; rewrite Hl; simpl; exact Hs.
    + apply LookupRank_fn_iff in Hr1.
      apply LookupRank_fn_iff in Hr2.
      apply LookupMeta_fn_iff in Hm1.
      apply LookupMeta_fn_iff in Hm2.
      rewrite bplSize_spec in Hs1.
      rewrite bplSize_spec in Hs2.
      subst delta5; subst delta'.
      apply ArrayLoad_fn_iff in Hal.
      apply Arraystore_fn_iff in Has.
      destruct (ge1_facts n5 Hge) as [E1 [E2 _]].
      assert (E3 : Nat.eqb n5 n5 = true) by apply Nat.eqb_refl.
      assert (E4 : Nat.eqb (bplSize_fn bnds) (bplSize_fn bnds') = true).
      { rewrite Hs1, Hs2; apply Nat.eqb_refl. }
      unfold copyOut_fn.
      simpl.
      rewrite Hr1; simpl; rewrite Hr2; simpl.
      rewrite E1, E2, E3; simpl.
      rewrite Hm1; simpl; rewrite Hm2; simpl.
      rewrite E4; simpl.
      rewrite Hal; simpl.
      exact Has.
  - intros H.
    destruct src as [bs ds].
    destruct dst as [bd dd].
    unfold copyOut_fn in H.
    simpl in H.
    revert H.
    destruct (lookupRank_fn mm bs) as [rs |] eqn:Ers; intro H; simpl in H;
      [ | discriminate ].
    revert H.
    destruct (lookupRank_fn mm bd) as [rd |] eqn:Erd; intro H; simpl in H;
      [ | discriminate ].
    revert H.
    destruct (andb (Nat.eqb rs 0) (Nat.eqb rd 0)) eqn:Ec1; intro H; simpl in H.
    + apply Bool.andb_true_iff in Ec1.
      destruct Ec1 as [E1 E2].
      apply Nat.eqb_eq in E1.
      apply Nat.eqb_eq in E2.
      revert H.
      destruct (load_fn mm (ell_Loc bs ds)) as [val | er out] eqn:El;
        intro H; simpl in H;
        [ | discriminate ].
      apply (CpOut_Scalar mm bs ds bd dd mm' rs rd val).
      * apply LookupRank_fn_iff. exact Ers.
      * exact E1.
      * apply LookupRank_fn_iff. exact Erd.
      * exact E2.
      * apply Load_fn_iff. exact El.
      * apply Store_fn_iff. exact H.
    + revert H.
      destruct (andb (Nat.leb 1 rs) (Nat.eqb rs rd)) eqn:Ec2; intro H; simpl in H;
        [ | discriminate ].
      apply Bool.andb_true_iff in Ec2.
      destruct Ec2 as [E1 E2].
      apply Nat.eqb_eq in E2.
      subst rd.
      revert H.
      destruct (andb (Nat.eqb ds 0) (Nat.eqb dd 0)) eqn:Ec3; intro H; simpl in H;
        [ | discriminate ].
      apply Bool.andb_true_iff in Ec3.
      destruct Ec3 as [E3 E4].
      apply Nat.eqb_eq in E3.
      apply Nat.eqb_eq in E4.
      revert H.
      destruct (lookupMeta_fn mm bs) as [mts |] eqn:Ems; intro H; simpl in H;
        [ | discriminate ].
      revert H.
      destruct (lookupMeta_fn mm bd) as [mtd |] eqn:Emd; intro H; simpl in H;
        [ | discriminate ].
      destruct mts as [kds atss bnds tys rks mus].
      destruct mtd as [kdd atsd bndd tyd rkd mud].
      simpl in H.
      revert H.
      destruct (Nat.eqb (bplSize_fn bnds) (bplSize_fn bndd)) eqn:Eb;
        intro H; simpl in H;
        [ | discriminate ].
      apply Nat.eqb_eq in Eb.
      revert H.
      destruct (arrayLoad_fn mm (ell_Loc bs ds)) as [vl | er out] eqn:Eal;
        intro H; simpl in H;
        [ | discriminate ].
      pose proof (lookupRank_meta _ _ _ _ _ _ _ _ _ Ers Ems) as Hk1.
      pose proof (lookupRank_meta _ _ _ _ _ _ _ _ _ Erd Emd) as Hk2.
      subst rks; subst rkd.
      subst ds; subst dd.
      apply (CpOut_Array mm bs 0 bd 0 mm' rs
               kds atss bnds tys mus kdd atsd bndd tyd mud
               (bplSize_fn bnds) vl).
      * apply LookupRank_fn_iff. exact Ers.
      * exact (proj1 (Nat.leb_le 1 rs) E1).
      * apply LookupRank_fn_iff. exact Erd.
      * apply LookupMeta_fn_iff. exact Ems.
      * apply LookupMeta_fn_iff. exact Emd.
      * apply bplSize_spec.
      * rewrite bplSize_spec. symmetry. exact Eb.
      * reflexivity.
      * reflexivity.
      * apply ArrayLoad_fn_iff. exact Eal.
      * apply Arraystore_fn_iff. exact H.
Qed.

Lemma BlCat_fn_iff : forall b1 b2 b3,
  BlCat b1 b2 b3 <-> blCat_fn b1 b2 = b3.
Proof.
  intros b1 b2 b3. split.
  - intros H.
    induction H as [bl5
                   | s5 bl5 bl' bl'' Hc IH
                   | bl5 bl' bl'' Hc IH
                   | bl5 bl' bl'' Hc IH
                   | rt5 bl5 bl' bl'' Hc IH].
    + reflexivity.
    + simpl; rewrite IH; reflexivity.
    + simpl; rewrite IH; reflexivity.
    + simpl; rewrite IH; reflexivity.
    + simpl; rewrite IH; reflexivity.
  - revert b3.
    induction b1 as [st rest IH | rest IH | rest IH | | rt rest IH];
      intros b3 H; simpl in H; subst b3.
    + apply BlCat_Stmt. apply IH. reflexivity.
    + apply BlCat_Exit. apply IH. reflexivity.
    + apply BlCat_Cycle. apply IH. reflexivity.
    + apply BlCat_Eps.
    + apply BlCat_Runtime. apply IH. reflexivity.
Qed.

(* --- procedure environment, environments ----------------------------- *)

Lemma LookupFun_fn_iff : forall g fn ty fb,
  LookupFun g fn ty fb <-> lookupFun_fn g fn = Some (ty, fb).
Proof.
  intros g fn ty fb. split.
  - intros H.
    induction H as [G5 f5 tau5 fbody5
                   | G5 f' tau' fbody' f5 tau5 fbody5 Hneq Hlk IH
                   | G5 p5 fbody' f5 tau5 fbody5 Hlk IH].
    + simpl. rewrite Nat.eqb_refl. reflexivity.
    + simpl. destruct (Nat.eqb _ _) eqn:E.
      * apply Nat.eqb_eq in E. contradiction.
      * exact IH.
    + simpl. exact IH.
  - revert fn ty fb.
    induction g as [| g' IH f' ty' fb' | g' IH p' fb'];
      intros fn ty fb H; simpl in H.
    + discriminate.
    + destruct (Nat.eqb fn f') eqn:E.
      * apply Nat.eqb_eq in E.
        inversion H; subst.
        apply LkFun_Hit.
      * apply Nat.eqb_neq in E.
        apply LkFun_SkipFun.
        -- exact E.
        -- apply IH. exact H.
    + apply LkFun_SkipSub.
      apply IH. exact H.
Qed.

Lemma LookupSub_fn_iff : forall g sub fb,
  LookupSub g sub fb <-> lookupSub_fn g sub = Some fb.
Proof.
  intros g sub fb. split.
  - intros H.
    induction H as [G5 p5 fbody5
                   | G5 p' fbody' p5 fbody5 Hneq Hlk IH
                   | G5 f5 tau5 fbody' p5 fbody5 Hlk IH].
    + simpl. rewrite Nat.eqb_refl. reflexivity.
    + simpl. destruct (Nat.eqb _ _) eqn:E.
      * apply Nat.eqb_eq in E. contradiction.
      * exact IH.
    + simpl. exact IH.
  - revert sub fb.
    induction g as [| g' IH f' ty' fb' | g' IH p' fb'];
      intros sub fb H; simpl in H.
    + discriminate.
    + apply LkSub_SkipFun.
      apply IH. exact H.
    + destruct (Nat.eqb sub p') eqn:E.
      * apply Nat.eqb_eq in E.
        inversion H; subst.
        apply LkSub_Hit.
      * apply Nat.eqb_neq in E.
        apply LkSub_SkipSub.
        -- exact E.
        -- apply IH. exact H.
Qed.

Lemma BuildProcs_fn_iff : forall dfl g,
  BuildProcs dfl g <-> buildProcs_fn dfl = g.
Proof.
  intros dfl g. split.
  - intros H.
    induction H as [| f5 xl tau5 fb5 dfl' G5 Hb IH
                    | p5 xl fb5 dfl' G5 Hb IH].
    + reflexivity.
    + simpl; rewrite IH; reflexivity.
    + simpl; rewrite IH; reflexivity.
  - revert g.
    induction dfl as [| d rest IH]; intros g H.
    + simpl in H. subst g.
      apply BldP_Nil.
    + destruct d as [fn xl ty fb | sub xl fb]; simpl in H; subst g.
      * apply BldP_Fun.
        apply IH. reflexivity.
      * apply BldP_Sub.
        apply IH. reflexivity.
Qed.

Lemma EnvUnion_fn_iff : forall l1 l2 l3,
  EnvUnion l1 l2 l3 <-> envUnion_fn l1 l2 = l3.
Proof.
  intros l1 l2 l3. split.
  - intros H.
    induction H as [L5 | L5 x5 ell5 L' L'' Hu IH].
    + reflexivity.
    + simpl; rewrite IH; reflexivity.
  - revert l2 l3.
    induction l1 as [| rest IH y loc]; intros l2 l3 H; simpl in H.
    + subst l3.
      apply EnvUn_Empty.
    + subst l3.
      apply EnvUn_Cons.
      apply IH. reflexivity.
Qed.

Lemma EnvMinus_fn_iff : forall env lpar res_env,
  EnvMinus env lpar res_env <-> envMinus_fn env lpar = res_env.
Proof.
  intros env lpar res_env. split.
  - intros H.
    induction H as [L1
                   | L_5 x5 ell5 L1 L' Hin Hm IH
                   | L_5 x5 ell5 L1 L' Hnot Hm IH].
    + reflexivity.
    + apply InDomL_fn_iff in Hin.
      simpl; rewrite Hin; simpl; exact IH.
    + apply NotInDomL_fn_iff in Hnot.
      unfold notInDomL_fn in Hnot.
      apply Bool.negb_true_iff in Hnot.
      simpl; rewrite Hnot; simpl; rewrite IH; reflexivity.
  - revert res_env.
    induction env as [| rest IH y loc]; intros res_env H; simpl in H.
    + subst res_env.
      apply EnvMin_Empty.
    + revert H.
      destruct (inDomL_fn lpar y) eqn:E; intro H; simpl in H.
      * apply EnvMin_Skip.
        -- apply InDomL_fn_iff. exact E.
        -- apply IH. exact H.
      * subst res_env.
        apply EnvMin_Keep.
        -- apply NotInDomL_fn_iff.
           unfold notInDomL_fn.
           rewrite E.
           reflexivity.
        -- apply IH. reflexivity.
Qed.

Arguments dealloc_fn : simpl never.
Arguments lookupAttrs_fn : simpl never.
Arguments freeOne_fn : simpl never.

Lemma FreeOne_fn_iff : forall mm bid mm',
  FreeOne mm bid mm' <-> freeOne_fn mm bid = Ok mm'.
Proof.
  intros mm bid mm'. split.
  - intros H.
    destruct H as
      [ ? ? ? ats Ha Hn Hd
      | ? ? ? ats ? ? ? ? Ha Hal Hz Hl Hd1 Hd2
      | ? ? ? ats ? Ha Hal Hz Hl Hd ].
    + apply LookupAttrs_fn_iff in Ha.
      apply AttrNotIn_fn_iff in Hn.
      apply Dealloc_fn_iff in Hd.
      unfold freeOne_fn.
      rewrite Ha. simpl.
      rewrite Hn.
      exact Hd.
    + subst.
      apply LookupAttrs_fn_iff in Ha.
      apply AttrIn_fn_iff in Hal.
      apply Load_fn_iff in Hl.
      apply Dealloc_fn_iff in Hd1.
      apply Dealloc_fn_iff in Hd2.
      assert (Hn : attrNotIn_fn attr_Allocatable ats = false).
      { unfold attrNotIn_fn. unfold attrIn_fn in Hal. rewrite Hal; reflexivity. }
      unfold freeOne_fn.
      rewrite Ha. simpl.
      rewrite Hn, Hl. simpl.
      rewrite Hd1. simpl.
      exact Hd2.
    + subst.
      apply LookupAttrs_fn_iff in Ha.
      apply AttrIn_fn_iff in Hal.
      apply Load_fn_iff in Hl.
      apply Dealloc_fn_iff in Hd.
      assert (Hn : attrNotIn_fn attr_Allocatable ats = false).
      { unfold attrNotIn_fn. unfold attrIn_fn in Hal. rewrite Hal; reflexivity. }
      unfold freeOne_fn.
      rewrite Ha. simpl.
      rewrite Hn, Hl. simpl.
      exact Hd.
  - intros H.
    unfold freeOne_fn in H.
    revert H.
    destruct (lookupAttrs_fn mm bid) as [ats |] eqn:Ea; intro H; simpl in H;
      [ | discriminate ].
    revert H.
    destruct (attrNotIn_fn attr_Allocatable ats) eqn:En; intro H; simpl in H.
    + apply (FreeOne_Plain mm bid mm' ats).
      * apply LookupAttrs_fn_iff. exact Ea.
      * apply AttrNotIn_fn_iff. exact En.
      * apply Dealloc_fn_iff. exact H.
    + assert (Hal : AttrIn attr_Allocatable ats).
      { apply AttrIn_fn_iff. unfold attrIn_fn. unfold attrNotIn_fn in En.
        apply Bool.negb_false_iff in En. exact En. }
      revert H.
      destruct (load_fn mm (ell_Loc bid 0)) as [w | er out] eqn:El;
        intro H; simpl in H;
        [ | discriminate ].
      destruct w as [z5 | r5 | bv5 | cc5 | b' d' | | ]; simpl in H;
        try discriminate.
      * revert H.
        destruct (dealloc_fn mm b') as [m1 | er out] eqn:Ed1;
          intro H; simpl in H;
          [ | discriminate ].
        apply (FreeOne_AllocRef mm bid mm' ats 0 b' d' m1).
        -- apply LookupAttrs_fn_iff. exact Ea.
        -- exact Hal.
        -- reflexivity.
        -- apply Load_fn_iff. exact El.
        -- apply Dealloc_fn_iff. exact Ed1.
        -- apply Dealloc_fn_iff. exact H.
      * apply (FreeOne_AllocNull mm bid mm' ats 0).
        -- apply LookupAttrs_fn_iff. exact Ea.
        -- exact Hal.
        -- reflexivity.
        -- apply Load_fn_iff. exact El.
        -- apply Dealloc_fn_iff. exact H.
Qed.

Lemma FreeLocals_fn_iff : forall env mm mm',
  FreeLocals env mm mm' <-> freeLocals_fn env mm = Ok mm'.
Proof.
  intros env mm mm'. split.
  - intros H.
    induction H as [M5 | L5 x5 b5 delta5 M_5 M' M1 Hf Hl IH].
    + reflexivity.
    + apply FreeOne_fn_iff in Hf.
      simpl; rewrite Hf; simpl; exact IH.
  - revert mm mm'.
    induction env as [| rest IH y loc]; intros mm mm' H; simpl in H.
    + inversion H; subst.
      apply FreeLoc_Empty.
    + destruct loc as [bid off]; simpl in H.
      revert H.
      destruct (freeOne_fn mm bid) as [m1 | er out] eqn:Ef;
        intro H; simpl in H;
        [ | discriminate ].
      apply (FreeLoc_Cons rest y bid off mm mm' m1).
      * apply FreeOne_fn_iff. exact Ef.
      * apply IH. exact H.
Qed.

Lemma teardown_fn_iff : forall lloc lpar lp sm mm mm',
  teardown_fn lloc lpar lp sm mm = Ok mm' <->
  exists l3 l4 m3,
    EnvMinus lp lpar l3 /\ EnvUnion lloc l3 l4 /\
    FreeLocals l4 mm m3 /\ UnlockAll sm m3 mm'.
Proof.
  intros lloc lpar lp sm mm mm'. split.
  - intros H.
    unfold teardown_fn in H.
    cbv zeta in H.
    revert H.
    destruct (freeLocals_fn (envUnion_fn lloc (envMinus_fn lp lpar)) mm)
      as [m3 | er out] eqn:Ef;
      intro H; simpl in H;
      [ | discriminate ].
    exists (envMinus_fn lp lpar),
           (envUnion_fn lloc (envMinus_fn lp lpar)),
           m3.
    repeat split.
    + apply EnvMinus_fn_iff. reflexivity.
    + apply EnvUnion_fn_iff. reflexivity.
    + apply FreeLocals_fn_iff. exact Ef.
    + apply UnlockAll_fn_iff. exact H.
  - intros [l3 [l4 [m3 [Hm [Hu [Hf Hl]]]]]].
    apply EnvMinus_fn_iff in Hm.
    apply EnvUnion_fn_iff in Hu.
    apply FreeLocals_fn_iff in Hf.
    apply UnlockAll_fn_iff in Hl.
    unfold teardown_fn.
    cbv zeta.
    rewrite Hm.
    rewrite Hu.
    rewrite Hf.
    simpl.
    exact Hl.
Qed.

(* --- parameter passing predicates ------------------------------------- *)

Lemma attrIn_notIn_false : forall a ats,
  attrIn_fn a ats = true -> attrNotIn_fn a ats = false.
Proof.
  intros a ats H.
  unfold attrIn_fn in H.
  unfold attrNotIn_fn.
  now rewrite H.
Qed.

Lemma attrNotIn_false_in : forall a ats,
  attrNotIn_fn a ats = false -> attrIn_fn a ats = true.
Proof.
  intros a ats H.
  unfold attrNotIn_fn in H.
  unfold attrIn_fn.
  apply Bool.negb_false_iff in H.
  exact H.
Qed.

Lemma CopyInP_fn_iff : forall pa, CopyInP pa <-> copyIn_fn pa = true.
Proof.
  intros pa. split.
  - intros H.
    destruct H as [? ats ? Hp Ha].
    apply AttrNotIn_fn_iff in Hp.
    apply AttrNotIn_fn_iff in Ha.
    change (andb (attrNotIn_fn attr_Pointer ats)
                 (attrNotIn_fn attr_Allocatable ats) = true).
    now rewrite Hp, Ha.
  - intros H.
    destruct pa as [md ty ats sh x5].
    destruct md; destruct sh; try discriminate H.
    change (andb (attrNotIn_fn attr_Pointer ats)
                 (attrNotIn_fn attr_Allocatable ats) = true) in H.
    apply Bool.andb_true_iff in H.
    destruct H as [H1 H2].
    apply AttrNotIn_fn_iff in H1.
    apply AttrNotIn_fn_iff in H2.
    apply CopyIn_ScalarIn; assumption.
Qed.

Lemma NotCopyInP_fn_iff : forall pa, NotCopyInP pa <-> copyIn_fn pa = false.
Proof.
  intros pa. split.
  - intros H.
    destruct H as
      [ ? ? ? ? | ? ? ? ? | ? ? ? ? | ? ? ? ?
      | ? ats sh ? Hp | ? ats sh ? Ha ].
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + apply AttrIn_fn_iff in Hp.
      apply attrIn_notIn_false in Hp.
      destruct sh as [bel | nn | ].
      * reflexivity.
      * reflexivity.
      * change (andb (attrNotIn_fn attr_Pointer ats)
                     (attrNotIn_fn attr_Allocatable ats) = false).
        now rewrite Hp.
    + apply AttrIn_fn_iff in Ha.
      apply attrIn_notIn_false in Ha.
      destruct sh as [bel | nn | ].
      * reflexivity.
      * reflexivity.
      * change (andb (attrNotIn_fn attr_Pointer ats)
                     (attrNotIn_fn attr_Allocatable ats) = false).
        rewrite Ha.
        apply Bool.andb_false_r.
  - intros H.
    destruct pa as [md ty ats sh x5].
    destruct md.
    + destruct sh as [bel | nn | ].
      * apply NCopyIn_InExplicit.
      * apply NCopyIn_InDeferred.
      * change (andb (attrNotIn_fn attr_Pointer ats)
                     (attrNotIn_fn attr_Allocatable ats) = false) in H.
        apply Bool.andb_false_iff in H.
        destruct H as [H | H].
        -- apply attrNotIn_false_in in H.
           apply AttrIn_fn_iff in H.
           apply NCopyIn_InPtr.
           exact H.
        -- apply attrNotIn_false_in in H.
           apply AttrIn_fn_iff in H.
           apply NCopyIn_InAlloc.
           exact H.
    + apply NCopyIn_Out.
    + apply NCopyIn_InOut.
Qed.

Arguments lookupRank_fn : simpl never.

Lemma MatchRank_fn_iff : forall sh mm loc ex,
  MatchRank sh mm loc ex <-> matchRank_fn sh mm loc ex = true.
Proof.
  intros sh mm loc ex. split.
  - intros H.
    destruct H as
      [ M5 l5 v5
      | M5 l5 op e5
      | M5 l5 e1 op e2
      | M5 l5 x5 el
      | M5 b5 d5 x5 n5 Hr Hn
      | n5 M5 b5 d5 x5 Hr Hd ].
    + destruct l5 as [b d]; reflexivity.
    + destruct l5 as [b d]; reflexivity.
    + destruct l5 as [b d]; reflexivity.
    + destruct l5 as [b d]; reflexivity.
    + apply LookupRank_fn_iff in Hr.
      subst n5.
      unfold matchRank_fn.
      try simpl.
      rewrite Hr; reflexivity.
    + apply LookupRank_fn_iff in Hr.
      subst d5.
      unfold matchRank_fn.
      try simpl.
      rewrite Hr; simpl; rewrite (Nat.eqb_refl n5); reflexivity.
  - intros H.
    destruct loc as [bid off].
    destruct ex as [val | lvx | op e1 | e1 op e2].
    + destruct sh as [bel | nn | ];
        unfold matchRank_fn in H; try simpl in H; try discriminate H.
      apply MtRk_NonNameVal.
    + destruct lvx as [var | var idxs].
      * destruct sh as [bel | nn | ];
          unfold matchRank_fn in H; try simpl in H.
        -- discriminate H.
        -- revert H.
           destruct (lookupRank_fn mm bid) as [rk |] eqn:Er;
             intro H; try simpl in H;
             [ | discriminate ].
           apply Bool.andb_true_iff in H.
           destruct H as [E1 E2].
           apply Nat.eqb_eq in E1.
           apply Nat.eqb_eq in E2.
           subst rk.
           apply (MtRk_DeferredName nn mm bid off var).
           ++ apply LookupRank_fn_iff. exact Er.
           ++ exact E2.
        -- revert H.
           destruct (lookupRank_fn mm bid) as [rk |] eqn:Er;
             intro H; try simpl in H;
             [ | discriminate ].
           destruct rk as [| k]; try simpl in H; try discriminate H.
           apply (MtRk_NameScalar mm bid off var 0).
           ++ apply LookupRank_fn_iff. exact Er.
           ++ reflexivity.
      * destruct sh as [bel | nn | ];
          unfold matchRank_fn in H; try simpl in H; try discriminate H.
        apply MtRk_NonNameAcc.
    + destruct sh as [bel | nn | ];
        unfold matchRank_fn in H; try simpl in H; try discriminate H.
      apply MtRk_NonNameUn.
    + destruct sh as [bel | nn | ];
        unfold matchRank_fn in H; try simpl in H; try discriminate H.
      apply MtRk_NonNameBin.
Qed.

Lemma AttrReq_fn_iff : forall a ats ats',
  AttrReq a ats ats' <->
  orb (attrNotIn_fn a ats) (attrIn_fn a ats') = true.
Proof.
  intros a ats ats'. split.
  - intros H.
    destruct H as [? ? ? Hn | ? ? ? Hi Hi'].
    + apply Bool.orb_true_iff. left.
      apply AttrNotIn_fn_iff. exact Hn.
    + apply Bool.orb_true_iff. right.
      apply AttrIn_fn_iff. exact Hi'.
  - intros H.
    destruct (attrNotIn_fn a ats) eqn:En.
    + apply AttrReq_NotReq.
      apply AttrNotIn_fn_iff. exact En.
    + try rewrite En in H.
      simpl in H.
      apply AttrReq_Req.
      * apply AttrIn_fn_iff.
        apply attrNotIn_false_in. exact En.
      * apply AttrIn_fn_iff. exact H.
Qed.

Lemma DummyAttrs_fn_iff : forall pa mm loc,
  DummyAttrs pa mm loc <-> dummyAttrsOK_fn pa mm loc = true.
Proof.
  intros pa mm loc. split.
  - intros H.
    destruct H as [m5 ty ats osh x5 M5 b5 d5 ats' Hl Hp Ha].
    apply LookupAttrs_fn_iff in Hl.
    apply AttrReq_fn_iff in Hp.
    apply AttrReq_fn_iff in Ha.
    unfold dummyAttrsOK_fn.
    simpl.
    rewrite Hl.
    simpl.
    apply Bool.andb_true_iff.
    split; assumption.
  - intros H.
    destruct pa as [md ty ats osh x5].
    destruct loc as [bid off].
    unfold dummyAttrsOK_fn in H.
    simpl in H.
    revert H.
    destruct (lookupAttrs_fn mm bid) as [ats' |] eqn:El;
      intro H; simpl in H;
      [ | discriminate ].
    apply Bool.andb_true_iff in H.
    destruct H as [H1 H2].
    apply (DumAt_OK md ty ats osh x5 mm bid off ats').
    + apply LookupAttrs_fn_iff. exact El.
    + apply AttrReq_fn_iff. exact H1.
    + apply AttrReq_fn_iff. exact H2.
Qed.

Lemma AssocLoc_fn_iff : forall pa mm loc loc',
  AssocLoc pa mm loc loc' <-> assocLoc_fn pa mm loc = Ok loc'.
Proof.
  intros pa mm loc loc'. split.
  - intros H.
    destruct H as
      [ ? ? ats ? ? ? ? Hp
      | ? ? ats ? ? ? ? Ha
      | ? ? ats ? ? ? ? ? Hp Ha Hr ].
    + apply AttrIn_fn_iff in Hp.
      unfold assocLoc_fn.
      try simpl.
      now rewrite Hp.
    + apply AttrIn_fn_iff in Ha.
      unfold assocLoc_fn.
      try simpl.
      now rewrite Ha, Bool.orb_true_r.
    + apply AttrNotIn_fn_iff in Hp.
      apply AttrNotIn_fn_iff in Ha.
      unfold attrNotIn_fn in Hp, Ha.
      apply Bool.negb_true_iff in Hp.
      apply Bool.negb_true_iff in Ha.
      change (attrIn_fn attr_Pointer ats = false) in Hp.
      change (attrIn_fn attr_Allocatable ats = false) in Ha.
      apply ResolveLoc_fn_iff in Hr.
      unfold assocLoc_fn.
      try simpl.
      rewrite Hp, Ha.
      exact Hr.
  - intros H.
    destruct pa as [md ty ats sh x5].
    unfold assocLoc_fn in H.
    try simpl in H.
    revert H.
    destruct (attrIn_fn attr_Pointer ats) eqn:Ep; intro H; try simpl in H.
    + inversion H; subst.
      eapply AsLoc_Ptr.
      apply AttrIn_fn_iff.
      exact Ep.
    + revert H.
      destruct (attrIn_fn attr_Allocatable ats) eqn:Ea; intro H;
        try simpl in H.
      * inversion H; subst.
        eapply AsLoc_Alloc.
        apply AttrIn_fn_iff.
        exact Ea.
      * apply (AsLoc_Ordinary md ty ats sh x5 mm loc loc').
        -- apply AttrNotIn_fn_iff.
           unfold attrNotIn_fn.
           unfold attrIn_fn in Ep.
           now rewrite Ep.
        -- apply AttrNotIn_fn_iff.
           unfold attrNotIn_fn.
           unfold attrIn_fn in Ea.
           now rewrite Ea.
        -- apply ResolveLoc_fn_iff.
           exact H.
Qed.

Lemma NotName_fn_iff : forall ex, NotName ex <-> notName_fn ex = true.
Proof.
  intros ex. split.
  - intros H.
    destruct H; reflexivity.
  - intros H.
    destruct ex as [val | lvx | op e1 | e1 op e2].
    + apply NName_Val.
    + destruct lvx as [var | var idxs].
      * try simpl in H.
        discriminate H.
      * apply NName_Acc.
    + apply NName_Un.
    + apply NName_Bin.
Qed.

Lemma ScalarLhs_fn_iff : forall l mm loc,
  ScalarLhs l mm loc <-> scalarLhs_fn l mm loc = true.
Proof.
  intros l mm loc. split.
  - intros H.
    destruct H as [x5 el M5 ell5 | x5 M5 b5 d5 n5 Hr Hn].
    + destruct ell5 as [b d]; reflexivity.
    + apply LookupRank_fn_iff in Hr.
      subst n5.
      unfold scalarLhs_fn.
      try simpl.
      rewrite Hr; reflexivity.
  - intros H.
    destruct l as [var | var idxs].
    + destruct loc as [bid off].
      unfold scalarLhs_fn in H.
      try simpl in H.
      revert H.
      destruct (lookupRank_fn mm bid) as [rk |] eqn:Er;
        intro H; try simpl in H;
        [ | discriminate ].
      destruct rk as [| k].
      * apply (SclLhs_Name var mm bid off 0).
        -- apply LookupRank_fn_iff. exact Er.
        -- reflexivity.
      * try simpl in H. discriminate H.
    + apply SclLhs_Element.
Qed.

Lemma ell_eqb_iff : forall a b0, ell_eqb a b0 = true <-> a = b0.
Proof.
  intros [b1 d1] [b2 d2]. unfold ell_eqb. simpl. split.
  - intros H.
    apply Bool.andb_true_iff in H. destruct H as [H1 H2].
    apply Nat.eqb_eq in H1. apply Nat.eqb_eq in H2.
    subst. reflexivity.
  - intros H. inversion H; subst.
    rewrite !Nat.eqb_refl; reflexivity.
Qed.

Lemma ell_eqb_false : forall a b0, a <> b0 -> ell_eqb a b0 = false.
Proof.
  intros a b0 Hn.
  destruct (ell_eqb a b0) eqn:E.
  - exfalso. apply Hn. apply ell_eqb_iff. exact E.
  - reflexivity.
Qed.

Lemma ell_eqb_false_neq : forall a b0, ell_eqb a b0 = false -> a <> b0.
Proof.
  intros a b0 E Heq. subst b0.
  assert (Hr : ell_eqb a a = true) by (apply ell_eqb_iff; reflexivity).
  rewrite Hr in E. discriminate E.
Qed.

Arguments ell_eqb : simpl never.

Lemma disjoint_nonlv_l : forall e1 e2 l1 l2,
  isNonLv e1 = true -> disjoint_fn e1 e2 l1 l2 = true.
Proof.
  intros e1 e2 l1 l2 H.
  unfold disjoint_fn.
  rewrite H; reflexivity.
Qed.

Lemma disjoint_nonlv_r : forall e1 e2 l1 l2,
  isNonLv e2 = true -> disjoint_fn e1 e2 l1 l2 = true.
Proof.
  intros e1 e2 l1 l2 H.
  unfold disjoint_fn.
  rewrite H, Bool.orb_true_r; reflexivity.
Qed.

Lemma Disjoint_fn_iff : forall e1 e2 loc1 loc2,
  Disjoint e1 e2 loc1 loc2 <-> disjoint_fn e1 e2 loc1 loc2 = true.
Proof.
  intros e1 e2 loc1 loc2. split.
  - intros H.
    destruct H as
      [ ? ? ? ? Hl Hx
      | ? ? ? ? ? Hl Hx
      | ? ? ? ? ? ? Hl
      | ? ? ? ? ? Hl Hx
      | ? ? ? ?
      | ? ? ? ? ?
      | ? ? ? ? ? ?
      | ? ? ? ?
      | ? ? ? ? ?
      | ? ? ? ? ? ? ].
    + unfold disjoint_fn. simpl.
      rewrite (ell_eqb_false _ _ Hl). simpl.
      apply Nat.eqb_neq in Hx.
      rewrite Hx; reflexivity.
    + unfold disjoint_fn. simpl.
      rewrite (ell_eqb_false _ _ Hl). simpl.
      apply Nat.eqb_neq in Hx.
      rewrite Hx; reflexivity.
    + unfold disjoint_fn. simpl.
      rewrite (ell_eqb_false _ _ Hl). simpl.
      reflexivity.
    + unfold disjoint_fn. simpl.
      rewrite (ell_eqb_false _ _ Hl). simpl.
      apply Nat.eqb_neq in Hx.
      rewrite Hx; reflexivity.
    + apply disjoint_nonlv_l; reflexivity.
    + apply disjoint_nonlv_l; reflexivity.
    + apply disjoint_nonlv_l; reflexivity.
    + apply disjoint_nonlv_r; reflexivity.
    + apply disjoint_nonlv_r; reflexivity.
    + apply disjoint_nonlv_r; reflexivity.
  - intros H.
    destruct e1 as [v1 | lv1 | o1 a1 | a1 o1 a2].
    + apply DisjE_NonLvL.
    + destruct e2 as [v2 | lv2 | o2 b1 | b1 o2 b2].
      * apply DisjE_NonLvRVal.
      * destruct lv1 as [x1 | x1 l1]; destruct lv2 as [x2 | x2 l2];
          unfold disjoint_fn in H; simpl in H; revert H;
          destruct (ell_eqb loc1 loc2) eqn:Ee; intro H; simpl in H;
          try discriminate H;
          pose proof (ell_eqb_false_neq _ _ Ee) as Hl.
        -- apply Bool.negb_true_iff in H.
           apply Nat.eqb_neq in H.
           apply DisjE_TwoNames; assumption.
        -- apply Bool.negb_true_iff in H.
           apply Nat.eqb_neq in H.
           apply DisjE_NameAcc; assumption.
        -- apply Bool.negb_true_iff in H.
           apply Nat.eqb_neq in H.
           apply DisjE_AccName; assumption.
        -- apply DisjE_TwoAcc; assumption.
      * apply DisjE_NonLvRUn.
      * apply DisjE_NonLvRBin.
    + apply DisjE_NonLvUn.
    + apply DisjE_NonLvBin.
Qed.

Lemma attrIn_false_notIn : forall a ats,
  attrIn_fn a ats = false -> attrNotIn_fn a ats = true.
Proof.
  intros a ats H.
  unfold attrIn_fn in H.
  unfold attrNotIn_fn.
  now rewrite H.
Qed.

Lemma attrNotIn_true_in_false : forall a ats,
  attrNotIn_fn a ats = true -> attrIn_fn a ats = false.
Proof.
  intros a ats H.
  unfold attrNotIn_fn in H.
  apply Bool.negb_true_iff in H.
  exact H.
Qed.

Lemma Aliasing_fn_iff : forall pa, Aliasing pa <-> aliasable_fn pa = true.
Proof.
  intros pa. split.
  - intros H.
    destruct H as [ ? ? ats ? ? Hp | ? ats ? ? Ht | ? ats ? ? Ht ].
    + apply AttrIn_fn_iff in Hp.
      unfold aliasable_fn.
      cbv beta iota.
      rewrite Hp; reflexivity.
    + apply AttrIn_fn_iff in Ht.
      unfold aliasable_fn.
      cbv beta iota.
      rewrite Ht; destruct (attrIn_fn attr_Pointer ats); reflexivity.
    + apply AttrIn_fn_iff in Ht.
      unfold aliasable_fn.
      cbv beta iota.
      rewrite Ht; destruct (attrIn_fn attr_Pointer ats); reflexivity.
  - intros H.
    destruct pa as [md ty ats sh y].
    unfold aliasable_fn in H.
    cbv beta iota in H.
    revert H.
    destruct (attrIn_fn attr_Pointer ats) eqn:Ep; intro H; simpl in H.
    + apply Alias_Ptr.
      apply AttrIn_fn_iff.
      exact Ep.
    + revert H.
      destruct (attrIn_fn attr_Target ats) eqn:Et; intro H; simpl in H.
      * destruct md.
        -- discriminate H.
        -- apply Alias_TargetOut.
           apply AttrIn_fn_iff.
           exact Et.
        -- apply Alias_TargetInOut.
           apply AttrIn_fn_iff.
           exact Et.
      * discriminate H.
Qed.

Lemma NotAliasing_fn_iff : forall pa, NotAliasing pa <-> aliasable_fn pa = false.
Proof.
  intros pa. split.
  - intros H.
    destruct H as [ ? ? ats ? ? Hp Ht | ? ats ? ? Hp Ht ].
    + apply AttrNotIn_fn_iff in Hp.
      apply AttrNotIn_fn_iff in Ht.
      apply attrNotIn_true_in_false in Hp.
      apply attrNotIn_true_in_false in Ht.
      unfold aliasable_fn.
      cbv beta iota.
      rewrite Hp, Ht; reflexivity.
    + apply AttrNotIn_fn_iff in Hp.
      apply AttrIn_fn_iff in Ht.
      apply attrNotIn_true_in_false in Hp.
      unfold aliasable_fn.
      cbv beta iota.
      rewrite Hp, Ht; reflexivity.
  - intros H.
    destruct pa as [md ty ats sh y].
    unfold aliasable_fn in H.
    cbv beta iota in H.
    revert H.
    destruct (attrIn_fn attr_Pointer ats) eqn:Ep; intro H; simpl in H.
    + discriminate H.
    + revert H.
      destruct (attrIn_fn attr_Target ats) eqn:Et; intro H; simpl in H.
      * destruct md.
        -- apply NAlias_TargetIn.
           ++ apply AttrNotIn_fn_iff.
              apply attrIn_false_notIn.
              exact Ep.
           ++ apply AttrIn_fn_iff.
              exact Et.
        -- discriminate H.
        -- discriminate H.
      * apply NAlias_Plain.
        -- apply AttrNotIn_fn_iff.
           apply attrIn_false_notIn.
           exact Ep.
        -- apply AttrNotIn_fn_iff.
           apply attrIn_false_notIn.
           exact Et.
Qed.

Lemma OneWritten_fn_iff : forall p p', OneWritten p p' <-> oneWritten_fn p p' = true.
Proof.
  intros [m1 t1 a1 s1 y1] [m2 t2 a2 s2 y2]. split.
  - intros H.
    destruct m1, m2; first [ reflexivity | inversion H ].
  - intros H.
    destruct m1, m2; first [ discriminate H | constructor ].
Qed.

Lemma oneWritten_false_modes : forall p p',
  oneWritten_fn p p' = false -> paramMode p = m_In /\ paramMode p' = m_In.
Proof.
  intros [m1 t1 a1 s1 y1] [m2 t2 a2 s2 y2] H.
  destruct m1, m2; first [ discriminate H | (split; reflexivity) ].
Qed.

Definition daTail (p p' : param) (ex e' : e) (oe oe' : oell) : bool :=
  match oe, oe' with
  | oell_None, _ => true
  | _, oell_None => true
  | oell_Some loc, oell_Some loc' =>
    match paramMode p, paramMode p' with
    | m_In, m_In => true
    | _, _ =>
      if orb (aliasable_fn p) (aliasable_fn p') then true
      else if oneWritten_fn p p' then disjoint_fn ex e' loc loc'
      else true
    end
  end.

Arguments daTail : simpl never.

Lemma disjAg_nil : forall p ex oe,
  disjointAgainst_fn p ex oe paramlist_Nil elist_Nil oellist_Nil = true.
Proof.
  intros. reflexivity.
Qed.

Lemma disjAg_cons : forall p ex oe p' e' oe' pl el oel,
  disjointAgainst_fn p ex oe (paramlist_Cons p' pl) (elist_Cons e' el)
    (oellist_Cons oe' oel)
  = if negb (disjointAgainst_fn p ex oe pl el oel)
    then false
    else daTail p p' ex e' oe oe'.
Proof.
  intros. reflexivity.
Qed.

Lemma inner_eq : forall p p' (A B : bool),
  (match paramMode p, paramMode p' with
   | m_In, m_In => true
   | _, _ => if A then true else if oneWritten_fn p p' then B else true
   end)
  = (if oneWritten_fn p p' then (if A then true else B) else true).
Proof.
  intros [m1 t1 a1 s1 y1] [m2 t2 a2 s2 y2] A B.
  destruct m1, m2; destruct A; destruct B; reflexivity.
Qed.

Lemma daTail_some : forall p p' ex e' loc loc',
  daTail p p' ex e' (oell_Some loc) (oell_Some loc') =
  if oneWritten_fn p p'
  then (if orb (aliasable_fn p) (aliasable_fn p') then true
        else disjoint_fn ex e' loc loc')
  else true.
Proof.
  intros p p' ex e' loc loc'.
  exact (inner_eq p p' (orb (aliasable_fn p) (aliasable_fn p'))
           (disjoint_fn ex e' loc loc')).
Qed.

Lemma daTail_none_l : forall p p' ex e' oe',
  daTail p p' ex e' oell_None oe' = true.
Proof.
  intros. reflexivity.
Qed.

Lemma daTail_none_r : forall p p' ex e' oe,
  daTail p p' ex e' oe oell_None = true.
Proof.
  intros p p' ex e' oe. destruct oe; reflexivity.
Qed.

Lemma daTail_in_in : forall t1 a1 s1 y1 t2 a2 s2 y2 ex e' l l',
  daTail (param_Param m_In t1 a1 s1 y1) (param_Param m_In t2 a2 s2 y2) ex e'
    (oell_Some l) (oell_Some l') = true.
Proof.
  intros. reflexivity.
Qed.

Lemma daTail_alias_l : forall p p' ex e' l l',
  aliasable_fn p = true ->
  daTail p p' ex e' (oell_Some l) (oell_Some l') = true.
Proof.
  intros p p' ex e' l l' H.
  rewrite daTail_some, H.
  destruct (oneWritten_fn p p'); reflexivity.
Qed.

Lemma daTail_alias_r : forall p p' ex e' l l',
  aliasable_fn p' = true ->
  daTail p p' ex e' (oell_Some l) (oell_Some l') = true.
Proof.
  intros p p' ex e' l l' H.
  rewrite daTail_some, H.
  destruct (oneWritten_fn p p'); destruct (aliasable_fn p); reflexivity.
Qed.

Lemma daTail_check : forall p p' ex e' l l',
  aliasable_fn p = false -> aliasable_fn p' = false ->
  oneWritten_fn p p' = true -> disjoint_fn ex e' l l' = true ->
  daTail p p' ex e' (oell_Some l) (oell_Some l') = true.
Proof.
  intros p p' ex e' l l' H1 H2 H3 H4.
  rewrite daTail_some, H1, H2, H3, H4; reflexivity.
Qed.

Lemma DisjAgainst_fn_iff : forall pa ex oe pl el oel,
  DisjAgainst pa ex oe pl el oel <->
  disjointAgainst_fn pa ex oe pl el oel = true.
Proof.
  intros pa ex oe pl el oel. split.
  - intros H.
    induction H as
      [ ? ? ?
      | ? ? ? ? ? ? ? ? Hr IH
      | ? ? ? ? ? ? ? ? Hr IH
      | ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? Hr IH
      | ? ? ? ? ? ? ? ? ? Hna Hna' How Hd Hr IH
      | ? ? ? ? ? ? ? ? ? Hal Hr IH
      | ? ? ? ? ? ? ? ? ? Hal Hr IH ].
    + apply disjAg_nil.
    + rewrite disjAg_cons, IH; simpl; apply daTail_none_l.
    + rewrite disjAg_cons, IH; simpl; apply daTail_none_r.
    + rewrite disjAg_cons, IH; simpl; apply daTail_in_in.
    + apply NotAliasing_fn_iff in Hna.
      apply NotAliasing_fn_iff in Hna'.
      apply OneWritten_fn_iff in How.
      apply Disjoint_fn_iff in Hd.
      rewrite disjAg_cons, IH; simpl.
      apply daTail_check; assumption.
    + apply Aliasing_fn_iff in Hal.
      rewrite disjAg_cons, IH; simpl.
      apply daTail_alias_l; exact Hal.
    + apply Aliasing_fn_iff in Hal.
      rewrite disjAg_cons, IH; simpl.
      apply daTail_alias_r; exact Hal.
  - revert el oel.
    induction pl as [| p' pl' IH]; intros el oel H.
    + destruct el as [| e' el']; destruct oel as [| oe' oel'];
        first [ apply DisjAg_Nil | discriminate H ].
    + destruct el as [| e' el'].
      { discriminate H. }
      destruct oel as [| oe' oel'].
      { discriminate H. }
      rewrite disjAg_cons in H.
      revert H.
      destruct (disjointAgainst_fn pa ex oe pl' el' oel') eqn:Er;
        intro H; simpl in H;
        [ | discriminate H ].
      assert (Hrec : DisjAgainst pa ex oe pl' el' oel')
        by (apply IH; exact Er).
      destruct oe as [| loc].
      * apply DisjAg_SkipNoneHead.
        exact Hrec.
      * destruct oe' as [| loc'].
        -- apply DisjAg_SkipNoneTail.
           exact Hrec.
        -- rewrite daTail_some in H.
           revert H.
           destruct (oneWritten_fn pa p') eqn:Ow; intro H; simpl in H.
           ++ revert H.
              destruct (aliasable_fn pa) eqn:Al1; intro H; simpl in H.
              ** apply DisjAg_SkipAliasL.
                 --- apply Aliasing_fn_iff.
                     exact Al1.
                 --- exact Hrec.
              ** revert H.
                 destruct (aliasable_fn p') eqn:Al2; intro H; simpl in H.
                 --- apply DisjAg_SkipAliasR.
                     +++ apply Aliasing_fn_iff.
                         exact Al2.
                     +++ exact Hrec.
                 --- apply DisjAg_Check.
                     +++ apply NotAliasing_fn_iff.
                         exact Al1.
                     +++ apply NotAliasing_fn_iff.
                         exact Al2.
                     +++ apply OneWritten_fn_iff.
                         exact Ow.
                     +++ apply Disjoint_fn_iff.
                         exact H.
                     +++ exact Hrec.
           ++ destruct (oneWritten_false_modes _ _ Ow) as [Hm1 Hm2].
              destruct pa as [md1 t1 a1 s1 y1].
              destruct p' as [md2 t2 a2 s2 y2].
              simpl in Hm1, Hm2.
              subst md1 md2.
              apply DisjAg_SkipTwoIn.
              exact Hrec.
Qed.

Lemma DisjointArgs_fn_iff : forall pl el oel,
  DisjointArgs pl el oel <-> disjointArgs_fn pl el oel = true.
Proof.
  intros pl el oel. split.
  - intros H.
    induction H as [| p pl' e el' oe oel' Hd Hr IH].
    + reflexivity.
    + apply DisjAgainst_fn_iff in Hd.
      simpl.
      rewrite Hd, IH; reflexivity.
  - revert el oel.
    induction pl as [| p pl' IH]; intros el oel H.
    + destruct el as [| e' el']; destruct oel as [| oe' oel'];
        first [ apply DisjArgs_Nil | discriminate H ].
    + destruct el as [| e' el'].
      { discriminate H. }
      destruct oel as [| oe' oel'].
      { discriminate H. }
      simpl in H.
      apply Bool.andb_true_iff in H.
      destruct H as [H1 H2].
      apply DisjArgs_Cons.
      * apply DisjAgainst_fn_iff. exact H1.
      * apply IH. exact H2.
Qed.

Lemma ActsToOells_fn_iff : forall al oel,
  ActsToOells al oel <-> actsToOells_fn al = oel.
Proof.
  intros al oel. split.
  - intros H.
    induction H as [| v5 al' oel' Ha IH | l1 l2 al' oel' Ha IH].
    + reflexivity.
    + simpl; rewrite IH; reflexivity.
    + simpl; rewrite IH; reflexivity.
  - revert oel.
    induction al as [| a rest IH]; intros oel H.
    + simpl in H. subst oel.
      apply ActOell_Nil.
    + destruct a as [val | l1 l2]; simpl in H; subst oel.
      * apply ActOell_Copy.
        apply IH. reflexivity.
      * apply ActOell_Alias.
        apply IH. reflexivity.
Qed.

(* ===================================================================== *)
(* 2. Fuel monotonicity                                                  *)
(* ===================================================================== *)

Definition res_incl {A : Type} (r1 r2 : res A) : Prop :=
  forall a, r1 = Ok a -> r2 = Ok a.

Lemma res_incl_refl : forall (A : Type) (r : res A), res_incl r r.
Proof.
  intros A r. unfold res_incl. intros a H. exact H.
Qed.

Lemma bind_incl : forall (A B : Type) (r1 r2 : res A) (k1 k2 : A -> res B),
  res_incl r1 r2 ->
  (forall a, res_incl (k1 a) (k2 a)) ->
  res_incl (bind r1 k1) (bind r2 k2).
Proof.
  intros A B r1 r2 k1 k2 Hr Hk.
  unfold res_incl in Hr, Hk |- *.
  intros b Hb.
  destruct r1 as [a | e out].
  - change (k1 a = Ok b) in Hb.
    assert (Hr2 : r2 = Ok a) by exact (Hr a eq_refl).
    rewrite Hr2.
    change (k2 a = Ok b).
    exact (Hk a b Hb).
  - change (Err e out = Ok b) in Hb.
    discriminate Hb.
Qed.

Lemma eval_lv_var : forall f g env mm var,
  eval_lv (Datatypes.S f) g env mm (lv_Var var)
  = ofOption ErrUnbound (lookupL_fn env var).
Proof. reflexivity. Qed.

Lemma eval_lv_arr : forall f g env mm var idxs,
  eval_lv (Datatypes.S f) g env mm (lv_ArrAcc var idxs)
  = bind (eval_lv f g env mm (lv_Var var)) (fun loc0 =>
    bind (resolveLoc_fn mm loc0) (fun loc1 =>
    match loc1 with
    | ell_Loc bid off =>
        bind (ofOption ErrUnbound (lookupRank_fn mm bid)) (fun rk =>
        if Nat.ltb rk 1 then fail ErrNoRule
        else bind (ofOption ErrUnbound (lookupMeta_fn mm bid)) (fun mt =>
             bind (eval_rvs f g env mm idxs) (fun idxs_v =>
             bind (arrayLoc_fn bid off mt idxs_v) (fun loc =>
             match loc with
             | (bid', off') => Ok (ell_Loc bid' off')
             end))))
    end)).
Proof. reflexivity. Qed.

Lemma eval_rv_val : forall f g env mm val,
  eval_rv (Datatypes.S f) g env mm (expr_Val val) = Ok val.
Proof. reflexivity. Qed.

Lemma eval_rv_var : forall f g env mm var,
  eval_rv (Datatypes.S f) g env mm (expr_LVal (lv_Var var))
  = bind (eval_lv f g env mm (lv_Var var)) (fun loc0 =>
    bind (resolveLoc_fn mm loc0) (fun loc1 =>
    match loc1 with
    | ell_Loc bid off =>
        bind (ofOption ErrUnbound (lookupRank_fn mm bid)) (fun rk =>
        if negb (Nat.eqb rk 0) then fail ErrNoRule
        else load_fn mm (ell_Loc bid off))
    end)).
Proof. reflexivity. Qed.

Lemma eval_rv_arr : forall f g env mm var idxs,
  eval_rv (Datatypes.S f) g env mm (expr_LVal (lv_ArrAcc var idxs))
  = bind (eval_lv f g env mm (lv_ArrAcc var idxs)) (fun loc =>
    load_fn mm loc).
Proof. reflexivity. Qed.

Lemma eval_rv_un : forall f g env mm op e1,
  eval_rv (Datatypes.S f) g env mm (expr_UnOp op e1)
  = bind (eval_rv f g env mm e1) (fun v1 => evalUnOp_fn op v1).
Proof. reflexivity. Qed.

Lemma eval_rv_bin : forall f g env mm e1 op e2,
  eval_rv (Datatypes.S f) g env mm (expr_BinOp e1 op e2)
  = bind (eval_rv f g env mm e1) (fun v1 =>
    bind (eval_rv f g env mm e2) (fun v2 =>
    evalBinOp_fn op v1 v2)).
Proof. reflexivity. Qed.

Lemma eval_rvs_nil : forall f g env mm,
  eval_rvs (Datatypes.S f) g env mm elist_Nil = Ok vlist_Nil.
Proof. reflexivity. Qed.

Lemma eval_rvs_cons : forall f g env mm e1 rest,
  eval_rvs (Datatypes.S f) g env mm (elist_Cons e1 rest)
  = bind (eval_rv f g env mm e1) (fun v1 =>
    bind (eval_rvs f g env mm rest) (fun vs =>
    Ok (vlist_Cons v1 vs))).
Proof. reflexivity. Qed.

Lemma eval_mono_aux : forall fuel : nat,
  (forall (fuel' : nat) g env mm l, fuel <= fuel' ->
     res_incl (eval_lv fuel g env mm l) (eval_lv fuel' g env mm l)) /\
  (forall (fuel' : nat) g env mm ex, fuel <= fuel' ->
     res_incl (eval_rv fuel g env mm ex) (eval_rv fuel' g env mm ex)) /\
  (forall (fuel' : nat) g env mm el, fuel <= fuel' ->
     res_incl (eval_rvs fuel g env mm el) (eval_rvs fuel' g env mm el)).
Proof.
  induction fuel as [| f IH].
  - repeat split;
      intros fuel' g env mm x Hle; unfold res_incl; intros a H;
      simpl in H; discriminate H.
  - destruct IH as [IHlv [IHrv IHrvs]].
    refine (conj _ (conj _ _)).
    + intros fuel' g env mm l Hle.
      destruct fuel' as [| f'].
      { exfalso. inversion Hle. }
      apply le_S_n in Hle.
      destruct l as [var | var idxs].
      * rewrite eval_lv_var, eval_lv_var.
        apply res_incl_refl.
      * rewrite eval_lv_arr, eval_lv_arr.
        apply bind_incl; [ apply IHlv; exact Hle | intro loc0; try cbv beta ].
        apply bind_incl; [ apply res_incl_refl | intro loc1; try cbv beta ].
        destruct loc1 as [bid off]; try cbv beta iota.
        apply bind_incl; [ apply res_incl_refl | intro rk; try cbv beta ].
        destruct (Nat.ltb rk 1); try cbv beta iota.
        { apply res_incl_refl. }
        apply bind_incl; [ apply res_incl_refl | intro mt; try cbv beta ].
        apply bind_incl; [ apply IHrvs; exact Hle | intro idxs_v; try cbv beta ].
        apply bind_incl; [ apply res_incl_refl | intro loc; try cbv beta ].
        apply res_incl_refl.
    + intros fuel' g env mm ex Hle.
      destruct fuel' as [| f'].
      { exfalso. inversion Hle. }
      apply le_S_n in Hle.
      destruct ex as [val | lvx | op e1 | e1 op e2].
      * rewrite eval_rv_val, eval_rv_val.
        apply res_incl_refl.
      * destruct lvx as [var | var idxs].
        -- rewrite eval_rv_var, eval_rv_var.
           apply bind_incl; [ apply IHlv; exact Hle | intro loc0; try cbv beta ].
           apply bind_incl; [ apply res_incl_refl | intro loc1; try cbv beta ].
           destruct loc1 as [bid off]; try cbv beta iota.
           apply bind_incl; [ apply res_incl_refl | intro rk; try cbv beta ].
           destruct (negb (Nat.eqb rk 0)); try cbv beta iota;
             apply res_incl_refl.
        -- rewrite eval_rv_arr, eval_rv_arr.
           apply bind_incl; [ apply IHlv; exact Hle | intro loc; try cbv beta ].
           apply res_incl_refl.
      * rewrite eval_rv_un, eval_rv_un.
        apply bind_incl; [ apply IHrv; exact Hle | intro v1; try cbv beta ].
        apply res_incl_refl.
      * rewrite eval_rv_bin, eval_rv_bin.
        apply bind_incl; [ apply IHrv; exact Hle | intro v1; try cbv beta ].
        apply bind_incl; [ apply IHrv; exact Hle | intro v2; try cbv beta ].
        apply res_incl_refl.
    + intros fuel' g env mm el Hle.
      destruct fuel' as [| f'].
      { exfalso. inversion Hle. }
      apply le_S_n in Hle.
      destruct el as [| e1 rest].
      * rewrite eval_rvs_nil, eval_rvs_nil.
        apply res_incl_refl.
      * rewrite eval_rvs_cons, eval_rvs_cons.
        apply bind_incl; [ apply IHrv; exact Hle | intro v1; try cbv beta ].
        apply bind_incl; [ apply IHrvs; exact Hle | intro vs; try cbv beta ].
        apply res_incl_refl.
Qed.

Lemma eval_lv_mono : forall (fuel fuel' : nat) g env mm l loc,
  fuel <= fuel' ->
  eval_lv fuel g env mm l = Ok loc -> eval_lv fuel' g env mm l = Ok loc.
Proof.
  intros fuel fuel' g env mm l loc Hle H.
  destruct (eval_mono_aux fuel) as [Hlv _].
  exact (Hlv fuel' g env mm l Hle loc H).
Qed.

Lemma eval_rv_mono : forall (fuel fuel' : nat) g env mm ex val,
  fuel <= fuel' ->
  eval_rv fuel g env mm ex = Ok val -> eval_rv fuel' g env mm ex = Ok val.
Proof.
  intros fuel fuel' g env mm ex val Hle H.
  destruct (eval_mono_aux fuel) as [_ [Hrv _]].
  exact (Hrv fuel' g env mm ex Hle val H).
Qed.

Lemma eval_rvs_mono : forall (fuel fuel' : nat) g env mm el vl,
  fuel <= fuel' ->
  eval_rvs fuel g env mm el = Ok vl -> eval_rvs fuel' g env mm el = Ok vl.
Proof.
  intros fuel fuel' g env mm el vl Hle H.
  destruct (eval_mono_aux fuel) as [_ [_ Hrvs]].
  exact (Hrvs fuel' g env mm el Hle vl H).
Qed.

Lemma evalBounds_mono : forall fuel fuel' bel g env mm bnds,
  fuel <= fuel' ->
  evalBounds_fn fuel bel g env mm = Ok bnds ->
  evalBounds_fn fuel' bel g env mm = Ok bnds.
Proof.
  intros fuel.
  induction fuel as [| f IH]; intros fuel' bel g env mm bnds Hle H.
  - simpl in H. discriminate H.
  - destruct fuel' as [| f'].
    { exfalso. inversion Hle. }
    apply le_S_n in Hle.
    destruct bel as [| [e1 e2] rest].
    + simpl in H. simpl. exact H.
    + simpl in H. simpl.
      revert H.
      destruct (eval_rv f g env mm e1) as [v1 | er out] eqn:E1;
        intro H; simpl in H;
        [ | discriminate H ].
      rewrite (eval_rv_mono f f' g env mm e1 v1 Hle E1).
      simpl.
      revert H.
      destruct (eval_rv f g env mm e2) as [v2 | er out] eqn:E2;
        intro H; simpl in H;
        [ | discriminate H ].
      rewrite (eval_rv_mono f f' g env mm e2 v2 Hle E2).
      simpl.
      destruct v1 as [z1 | r1 | bv1 | cc1 | b1 d1 | | ];
      destruct v2 as [z2 | r2 | bv2 | cc2 | b2 d2 | | ];
      try (simpl in H; discriminate H).
      simpl in H. simpl.
      revert H.
      destruct (evalBounds_fn f rest g env mm) as [b' | er out] eqn:Eb;
        intro H; simpl in H;
        [ | discriminate H ].
      rewrite (IH f' rest g env mm b' Hle Eb).
      simpl.
      exact H.
Qed.

Lemma eval_lv_incl : forall f f' g env mm l, f <= f' ->
  res_incl (eval_lv f g env mm l) (eval_lv f' g env mm l).
Proof.
  intros f f' g env mm l Hle.
  destruct (eval_mono_aux f) as [Hlv _].
  exact (Hlv f' g env mm l Hle).
Qed.

Lemma eval_rv_incl : forall f f' g env mm ex, f <= f' ->
  res_incl (eval_rv f g env mm ex) (eval_rv f' g env mm ex).
Proof.
  intros f f' g env mm ex Hle.
  destruct (eval_mono_aux f) as [_ [Hrv _]].
  exact (Hrv f' g env mm ex Hle).
Qed.

Definition ea_tail (f : nat) (p : param) (ex : e) (g : G) (env : L) (mm : M)
  (rest : actlist) : res actlist :=
  if copyIn_fn p then
    match ex with
    | expr_LVal (lv_Var var) =>
        bind (ofOption ErrUnbound (lookupL_fn env var)) (fun loc =>
        if negb (matchRank_fn osh_None mm loc ex) then fail ErrTypeMismatch
        else bind (eval_rv f g env mm ex) (fun val =>
             Ok (actlist_Cons (act_Copy val) rest)))
    | _ =>
        if negb (notName_fn ex) then fail ErrNoRule
        else bind (eval_rv f g env mm ex) (fun val =>
             Ok (actlist_Cons (act_Copy val) rest))
    end
  else
    match ex with
    | expr_LVal lv =>
        bind (eval_lv f g env mm lv) (fun loc0 =>
        let sh := match p with param_Param _ _ _ osh _ => osh end in
        if negb (matchRank_fn sh mm loc0 ex) then fail ErrTypeMismatch
        else if negb (dummyAttrsOK_fn p mm loc0) then fail ErrTypeMismatch
        else bind (assocLoc_fn p mm loc0) (fun loc =>
             Ok (actlist_Cons (act_Alias loc0 loc) rest)))
    | _ => fail ErrNoRule
    end.

Lemma evalActuals_cons_eq : forall f p prest ex erest g env mm,
  evalActuals_fn (Datatypes.S f) (paramlist_Cons p prest) (elist_Cons ex erest) g env mm
  = bind (evalActuals_fn f prest erest g env mm) (fun rest =>
    ea_tail f p ex g env mm rest).
Proof. reflexivity. Qed.

Lemma ea_default_mono : forall f f' ex g env mm rest, f <= f' ->
  res_incl
    (if negb (notName_fn ex) then (fail ErrNoRule : res actlist)
     else bind (eval_rv f g env mm ex) (fun val =>
          Ok (actlist_Cons (act_Copy val) rest)))
    (if negb (notName_fn ex) then (fail ErrNoRule : res actlist)
     else bind (eval_rv f' g env mm ex) (fun val =>
          Ok (actlist_Cons (act_Copy val) rest))).
Proof.
  intros f f' ex g env mm rest Hle.
  destruct (negb (notName_fn ex)).
  - apply res_incl_refl.
  - apply bind_incl.
    + apply eval_rv_incl. exact Hle.
    + intro v1. apply res_incl_refl.
Qed.

Lemma ea_tail_mono : forall f f' p ex g env mm rest, f <= f' ->
  res_incl (ea_tail f p ex g env mm rest) (ea_tail f' p ex g env mm rest).
Proof.
  intros f f' p ex g env mm rest Hle.
  unfold ea_tail.
  destruct (copyIn_fn p).
  - destruct ex as [val | lvx | op e1 | e1 op e2].
    + cbv beta iota. apply ea_default_mono. exact Hle.
    + destruct lvx as [var | var idxs].
      * cbv beta iota.
        apply bind_incl.
        -- apply res_incl_refl.
        -- intro loc. try cbv beta.
           destruct (negb (matchRank_fn _ _ _ _)).
           ++ apply res_incl_refl.
           ++ apply bind_incl.
              ** apply eval_rv_incl. exact Hle.
              ** intro v1. apply res_incl_refl.
      * cbv beta iota. apply ea_default_mono. exact Hle.
    + cbv beta iota. apply ea_default_mono. exact Hle.
    + cbv beta iota. apply ea_default_mono. exact Hle.
  - destruct ex as [val | lvx | op e1 | e1 op e2].
    + cbv beta iota. apply res_incl_refl.
    + cbv beta iota.
      apply bind_incl.
      * apply eval_lv_incl. exact Hle.
      * intro loc0. try cbv beta zeta iota.
        destruct (negb (matchRank_fn _ _ _ _)).
        -- apply res_incl_refl.
        -- destruct (negb (dummyAttrsOK_fn _ _ _)).
           ++ apply res_incl_refl.
           ++ apply bind_incl.
              ** apply res_incl_refl.
              ** intro loc. apply res_incl_refl.
    + cbv beta iota. apply res_incl_refl.
    + cbv beta iota. apply res_incl_refl.
Qed.

Lemma evalActuals_incl : forall fuel fuel' pl el g env mm, fuel <= fuel' ->
  res_incl (evalActuals_fn fuel pl el g env mm)
           (evalActuals_fn fuel' pl el g env mm).
Proof.
  induction fuel as [| f IH]; intros fuel' pl el g env mm Hle.
  - unfold res_incl. intros a H. simpl in H. discriminate H.
  - destruct fuel' as [| f'].
    { exfalso. inversion Hle. }
    apply le_S_n in Hle.
    destruct pl as [| p prest]; destruct el as [| ex erest].
    + simpl. apply res_incl_refl.
    + simpl. apply res_incl_refl.
    + simpl. apply res_incl_refl.
    + rewrite evalActuals_cons_eq.
      rewrite evalActuals_cons_eq.
      apply bind_incl.
      * apply IH. exact Hle.
      * intro rest. try cbv beta.
        apply ea_tail_mono. exact Hle.
Qed.

Lemma evalActuals_mono : forall fuel fuel' pl el g env mm al,
  fuel <= fuel' ->
  evalActuals_fn fuel pl el g env mm = Ok al ->
  evalActuals_fn fuel' pl el g env mm = Ok al.
Proof.
  intros fuel fuel' pl el g env mm al Hle H.
  exact (evalActuals_incl fuel fuel' pl el g env mm Hle al H).
Qed.

Lemma bindParams_mono : forall fuel fuel' g env mm pl el r,
  fuel <= fuel' ->
  bindParams_fn fuel g env mm pl el = Ok r ->
  bindParams_fn fuel' g env mm pl el = Ok r.
Proof.
  intros fuel fuel' g env mm pl el r Hle H.
  unfold bindParams_fn in H |- *.
  cbv zeta in H |- *.
  revert H.
  destruct (evalActuals_fn fuel pl el g env mm) as [al | er out] eqn:Ea;
    intro H; try simpl in H;
    [ | discriminate H ].
  rewrite (evalActuals_mono fuel fuel' pl el g env mm al Hle Ea).
  exact H.
Qed.

Arguments res_incl : simpl never.

Lemma res_incl_if : forall (A : Type) (c : bool) (x1 x2 y1 y2 : res A),
  res_incl x1 y1 -> res_incl x2 y2 ->
  res_incl (if c then x1 else x2) (if c then y1 else y2).
Proof.
  intros A c x1 x2 y1 y2 H1 H2.
  destruct c; assumption.
Qed.

Lemma incl_let_pair : forall (A B C : Type) (p : A * B) (k1 k2 : A -> B -> res C),
  (forall a b, res_incl (k1 a b) (k2 a b)) ->
  res_incl (match p with (a, b) => k1 a b end)
           (match p with (a, b) => k2 a b end).
Proof.
  intros A B C [a b] k1 k2 H.
  exact (H a b).
Qed.

Lemma evalBounds_incl : forall f f' bel g env mm, f <= f' ->
  res_incl (evalBounds_fn f bel g env mm) (evalBounds_fn f' bel g env mm).
Proof.
  intros f f' bel g env mm Hle.
  unfold res_incl.
  intros a H.
  exact (evalBounds_mono f f' bel g env mm a Hle H).
Qed.

Ltac incl_auto IH Hle :=
  repeat first
    [ exact (res_incl_refl _ _)
    | ( apply IH; exact Hle )
    | ( apply eval_rv_incl; exact Hle )
    | ( apply evalBounds_incl; exact Hle )
    | apply res_incl_if
    | ( apply incl_let_pair; intros ? ?; cbv beta )
    | ( apply bind_incl; [ | intro; cbv beta ] )
    | ( match goal with
        | |- context [allocScalar_fn ?a ?b ?c ?d ?e] =>
            destruct (allocScalar_fn a b c d e) as [? ?]; try cbv iota
        end )
    | ( match goal with
        | |- context [alloc_fn ?a ?b ?c ?d] =>
            destruct (alloc_fn a b c d) as [? ?]; try cbv iota
        end ) ].

Lemma initDecls_incl : forall fuel fuel' dl g env mm, fuel <= fuel' ->
  res_incl (initDecls_fn fuel dl g env mm) (initDecls_fn fuel' dl g env mm).
Proof.
  intros fuel.
  induction fuel as [| f IH]; intros fuel' dl g env mm Hle.
  - unfold res_incl.
    intros a H.
    simpl in H.
    discriminate H.
  - destruct fuel' as [| f'].
    { exfalso. inversion Hle. }
    apply le_S_n in Hle.
    destruct dl as [| d rest].
    + simpl. apply res_incl_refl.
    + destruct d as [ty ats sh var | ty ats sh var ex];
        destruct ty as [B1 | B1 | B1 | B1];
        destruct sh as [bel | rk | ];
        simpl; incl_auto IH Hle.
Qed.

Lemma initDecls_mono : forall fuel fuel' dl g env mm r,
  fuel <= fuel' ->
  initDecls_fn fuel dl g env mm = Ok r -> initDecls_fn fuel' dl g env mm = Ok r.
Proof.
  intros fuel fuel' dl g env mm r Hle H.
  exact (initDecls_incl fuel fuel' dl g env mm Hle r H).
Qed.

Lemma eval_rvs_incl : forall f f' g env mm el, f <= f' ->
  res_incl (eval_rvs f g env mm el) (eval_rvs f' g env mm el).
Proof.
  intros f f' g env mm el Hle.
  destruct (eval_mono_aux f) as [_ [_ Hrvs]].
  exact (Hrvs f' g env mm el Hle).
Qed.

Lemma bindParams_incl : forall f f' g env mm pl el, f <= f' ->
  res_incl (bindParams_fn f g env mm pl el) (bindParams_fn f' g env mm pl el).
Proof.
  intros f f' g env mm pl el Hle.
  unfold res_incl.
  intros r H.
  exact (bindParams_mono f f' g env mm pl el r Hle H).
Qed.

Lemma match_res_incl : forall (A B : Type) (r1 r2 : res A) (K1 K2 : A -> res B)
  (F1 F2 : err -> o -> res B),
  (forall (er : err) (out : o) (a : B), F1 er out <> Ok a) ->
  res_incl r1 r2 ->
  (forall a, res_incl (K1 a) (K2 a)) ->
  res_incl (match r1 with Ok a => K1 a | Err er out => F1 er out end)
           (match r2 with Ok a => K2 a | Err er out => F2 er out end).
Proof.
  intros A B r1 r2 K1 K2 F1 F2 Hf Hr Hk.
  unfold res_incl in *.
  intros b H.
  destruct r1 as [a | er out].
  - rewrite (Hr a eq_refl).
    exact (Hk a b H).
  - exfalso.
    exact (Hf er out b H).
Qed.

Ltac step_auto IHs IHr Hle :=
  repeat first
    [ apply res_incl_refl
    | ( apply bind_incl;
        [ first
            [ apply res_incl_refl
            | ( apply eval_lv_incl; exact Hle )
            | ( apply eval_rv_incl; exact Hle )
            | ( apply eval_rvs_incl; exact Hle )
            | ( apply evalBounds_incl; exact Hle )
            | ( apply bindParams_incl; exact Hle )
            | ( apply initDecls_incl; exact Hle )
            | ( apply IHs; exact Hle )
            | ( apply IHr; exact Hle ) ]
        | intro; try cbv beta ] )
    | ( apply match_res_incl;
        [ intros ? ? ? Hd; try cbv beta in Hd; discriminate Hd
        | first
            [ apply res_incl_refl
            | ( apply IHs; exact Hle )
            | ( apply IHr; exact Hle ) ]
        | intro; try cbv beta ] )
    | ( match goal with
        | |- context [match ?x with _ => _ end] =>
            match type of x with
            | res _ => fail
            | _ => destruct x
            end
        end ) ].

Lemma step_run_incl : forall fuel : nat,
  (forall fuel' g env mm bb, fuel <= fuel' ->
     res_incl (step_bl fuel g env mm bb) (step_bl fuel' g env mm bb)) /\
  (forall fuel' g env mm bb, fuel <= fuel' ->
     res_incl (run_bl fuel g env mm bb) (run_bl fuel' g env mm bb)).
Proof.
  induction fuel as [| f IH].
  - split;
      intros fuel' g env mm bb Hle;
      unfold res_incl; intros a H;
      simpl in H; discriminate H.
  - destruct IH as [IHs IHr].
    split.
    + intros fuel' g env mm bb Hle.
      destruct fuel' as [| f'].
      { exfalso. inversion Hle. }
      apply le_S_n in Hle.
      simpl step_bl.
      step_auto IHs IHr Hle.
    + intros fuel' g env mm bb Hle.
      destruct fuel' as [| f'].
      { exfalso. inversion Hle. }
      apply le_S_n in Hle.
      simpl run_bl.
      step_auto IHs IHr Hle.
Qed.

Lemma step_bl_mono : forall fuel fuel' g env mm bb r,
  fuel <= fuel' ->
  step_bl fuel g env mm bb = Ok r -> step_bl fuel' g env mm bb = Ok r.
Proof.
  intros fuel fuel' g env mm bb r Hle H.
  destruct (step_run_incl fuel) as [Hs _].
  exact (Hs fuel' g env mm bb Hle r H).
Qed.

Lemma run_bl_mono : forall fuel fuel' g env mm bb r,
  fuel <= fuel' ->
  run_bl fuel g env mm bb = Ok r -> run_bl fuel' g env mm bb = Ok r.
Proof.
  intros fuel fuel' g env mm bb r Hle H.
  destruct (step_run_incl fuel) as [_ Hr].
  exact (Hr fuel' g env mm bb Hle r H).
Qed.

Lemma run_prog_core_mono : forall fuel fuel' dl bb gp r,
  fuel <= fuel' ->
  bind (initDecls_fn fuel dl gp L_Empty M_Empty) (fun id0 =>
    match id0 with
    | (env, m1) =>
        bind (run_bl fuel gp env m1 bb) (fun r0 =>
        match r0 with
        | (_, m', oc) => Ok (m', oc)
        end)
    end) = Ok r ->
  bind (initDecls_fn fuel' dl gp L_Empty M_Empty) (fun id0 =>
    match id0 with
    | (env, m1) =>
        bind (run_bl fuel' gp env m1 bb) (fun r0 =>
        match r0 with
        | (_, m', oc) => Ok (m', oc)
        end)
    end) = Ok r.
Proof.
  intros fuel fuel' dl bb gp r Hle H.
  revert H.
  destruct (initDecls_fn fuel dl gp L_Empty M_Empty)
    as [[env m1] | er out] eqn:Ei;
    intro H; simpl in H;
    [ | discriminate H ].
  rewrite (initDecls_mono fuel fuel' dl gp L_Empty M_Empty (env, m1) Hle Ei).
  simpl.
  revert H.
  destruct (run_bl fuel gp env m1 bb)
    as [[[env' m2] oc] | er out] eqn:Er;
    intro H; simpl in H;
    [ | discriminate H ].
  rewrite (run_bl_mono fuel fuel' gp env m1 bb (env', m2, oc) Hle Er).
  simpl.
  exact H.
Qed.

Lemma run_program_mono : forall fuel fuel' pr r,
  fuel <= fuel' -> run_program fuel pr = Ok r -> run_program fuel' pr = Ok r.
Proof.
  intros fuel fuel' pr r Hle H.
  destruct pr as [mp].
  destruct mp as [x5 body].
  destruct body as [dl bb | dl bb dfl].
  - exact (run_prog_core_mono fuel fuel' dl bb G_Empty r Hle H).
  - exact (run_prog_core_mono fuel fuel' dl bb (buildProcs_fn dfl) r Hle H).
Qed.

(* ===================================================================== *)
(* 3. Soundness: interpreter Ok  ->  derivation                          *)
(* ===================================================================== *)

Axiom evalUnOp_spec : forall op val r,
  evalUnOp op val = Some r <-> evalUnOp_fn op val = Ok r.
Axiom evalBinOp_spec : forall op v1 v2 r,
  evalBinOp op v1 v2 = Some r <-> evalBinOp_fn op v1 v2 = Ok r.
Axiom arrayLoc_spec : forall bid off mt vl res0,
  arrayLoc bid off mt vl = Some res0 <-> arrayLoc_fn bid off mt vl = Ok res0.

Arguments resolveLoc_fn : simpl never.
Arguments arrayLoc_fn : simpl never.
Arguments evalUnOp_fn : simpl never.
Arguments evalBinOp_fn : simpl never.

Lemma eval_sound_aux : forall fuel : nat,
  (forall g env mm l loc,
     eval_lv fuel g env mm l = Ok loc -> EvalLV l g env mm loc) /\
  (forall g env mm ex val,
     eval_rv fuel g env mm ex = Ok val -> EvalRV ex g env mm val) /\
  (forall g env mm el vl,
     eval_rvs fuel g env mm el = Ok vl -> EvalRVS el g env mm vl).
Proof.
  induction fuel as [| f IH].
  - repeat split;
      intros g env mm x r H; simpl in H; discriminate H.
  - destruct IH as [IHlv [IHrv IHrvs]].
    refine (conj _ (conj _ _)).
    + intros g env mm l loc H.
      destruct l as [var | var idxs].
      * rewrite eval_lv_var in H.
        revert H.
        destruct (lookupL_fn env var) as [l0 | ] eqn:E;
          intro H; simpl in H;
          [ | discriminate H ].
        inversion H; subst.
        apply Lv_Var.
        apply LookupL_fn_iff.
        exact E.
      * rewrite eval_lv_arr in H.
        revert H.
        destruct (eval_lv f g env mm (lv_Var var)) as [loc0 | er out] eqn:E0;
          intro H; simpl in H;
          [ | discriminate H ].
        revert H.
        destruct (resolveLoc_fn mm loc0) as [loc1 | er out] eqn:E1;
          intro H; simpl in H;
          [ | discriminate H ].
        destruct loc1 as [bid off].
        simpl in H.
        revert H.
        destruct (lookupRank_fn mm bid) as [rk | ] eqn:Er;
          intro H; simpl in H;
          [ | discriminate H ].
        revert H.
        destruct (Nat.ltb rk 1) eqn:Elt;
          intro H; simpl in H;
          [ discriminate H | ].
        revert H.
        destruct (lookupMeta_fn mm bid) as [mt | ] eqn:Em;
          intro H; simpl in H;
          [ | discriminate H ].
        revert H.
        destruct (eval_rvs f g env mm idxs) as [iv | er out] eqn:Ei;
          intro H; simpl in H;
          [ | discriminate H ].
        revert H.
        destruct (arrayLoc_fn bid off mt iv) as [[bid' off'] | er out] eqn:Eal;
          intro H; simpl in H;
          [ | discriminate H ].
        inversion H; subst.
        apply (Lv_ArrayAcc var idxs g env mm bid' off' loc0 bid off rk mt iv).
        -- exact (IHlv _ _ _ _ _ E0).
        -- apply ResolveLoc_fn_iff. exact E1.
        -- apply LookupRank_fn_iff. exact Er.
        -- apply ltb1_false_ge. exact Elt.
        -- apply LookupMeta_fn_iff. exact Em.
        -- exact (IHrvs _ _ _ _ _ Ei).
        -- apply arrayLoc_spec. exact Eal.
    + intros g env mm ex val H.
      destruct ex as [v0 | lvx | op e1 | e1 op e2].
      * rewrite eval_rv_val in H.
        inversion H; subst.
        apply E_Val.
      * destruct lvx as [var | var idxs].
        -- rewrite eval_rv_var in H.
           revert H.
           destruct (eval_lv f g env mm (lv_Var var)) as [loc0 | er out] eqn:E0;
             intro H; simpl in H;
             [ | discriminate H ].
           destruct loc0 as [b0 d0].
           revert H.
           destruct (resolveLoc_fn mm (ell_Loc b0 d0)) as [loc1 | er out] eqn:E1;
             intro H; simpl in H;
             [ | discriminate H ].
           destruct loc1 as [bid off].
           simpl in H.
           revert H.
           destruct (lookupRank_fn mm bid) as [rk | ] eqn:Er;
             intro H; simpl in H;
             [ | discriminate H ].
           revert H.
           destruct (Nat.eqb rk 0) eqn:Ez;
             intro H; simpl in H;
             [ | discriminate H ].
           apply (E_Var var g env mm val b0 d0 bid off rk).
           ++ exact (IHlv _ _ _ _ _ E0).
           ++ apply ResolveLoc_fn_iff. exact E1.
           ++ apply LookupRank_fn_iff. exact Er.
           ++ exact (proj1 (Nat.eqb_eq _ _) Ez).
           ++ apply Load_fn_iff. exact H.
        -- rewrite eval_rv_arr in H.
           revert H.
           destruct (eval_lv f g env mm (lv_ArrAcc var idxs)) as [loc | er out]
             eqn:E0;
             intro H; simpl in H;
             [ | discriminate H ].
           apply (E_ArrayAcc var idxs g env mm val loc).
           ++ exact (IHlv _ _ _ _ _ E0).
           ++ apply Load_fn_iff. exact H.
      * rewrite eval_rv_un in H.
        revert H.
        destruct (eval_rv f g env mm e1) as [v1 | er out] eqn:E1;
          intro H; simpl in H;
          [ | discriminate H ].
        apply (E_Unary op e1 g env mm val v1).
        -- exact (IHrv _ _ _ _ _ E1).
        -- apply evalUnOp_spec. exact H.
      * rewrite eval_rv_bin in H.
        revert H.
        destruct (eval_rv f g env mm e1) as [v1 | er out] eqn:E1;
          intro H; simpl in H;
          [ | discriminate H ].
        revert H.
        destruct (eval_rv f g env mm e2) as [v2 | er out] eqn:E2;
          intro H; simpl in H;
          [ | discriminate H ].
        apply (E_Binary e1 op e2 g env mm val v1 v2).
        -- exact (IHrv _ _ _ _ _ E1).
        -- exact (IHrv _ _ _ _ _ E2).
        -- apply evalBinOp_spec. exact H.
    + intros g env mm el vl H.
      destruct el as [| e1 rest].
      * rewrite eval_rvs_nil in H.
        inversion H; subst.
        apply Ervs_Nil.
      * rewrite eval_rvs_cons in H.
        revert H.
        destruct (eval_rv f g env mm e1) as [v1 | er out] eqn:E1;
          intro H; simpl in H;
          [ | discriminate H ].
        revert H.
        destruct (eval_rvs f g env mm rest) as [vs | er out] eqn:E2;
          intro H; simpl in H;
          [ | discriminate H ].
        inversion H; subst.
        apply (Ervs_Cons e1 rest g env mm v1 vs).
        -- exact (IHrv _ _ _ _ _ E1).
        -- exact (IHrvs _ _ _ _ _ E2).
Qed.

Theorem eval_lv_sound : forall fuel g env mm l loc,
  eval_lv fuel g env mm l = Ok loc -> EvalLV l g env mm loc.
Proof.
  intros fuel g env mm l loc H.
  destruct (eval_sound_aux fuel) as [Hlv _].
  exact (Hlv g env mm l loc H).
Qed.

Theorem eval_rv_sound : forall fuel g env mm ex val,
  eval_rv fuel g env mm ex = Ok val -> EvalRV ex g env mm val.
Proof.
  intros fuel g env mm ex val H.
  destruct (eval_sound_aux fuel) as [_ [Hrv _]].
  exact (Hrv g env mm ex val H).
Qed.

Theorem eval_rvs_sound : forall fuel g env mm el vl,
  eval_rvs fuel g env mm el = Ok vl -> EvalRVS el g env mm vl.
Proof.
  intros fuel g env mm el vl H.
  destruct (eval_sound_aux fuel) as [_ [_ Hrvs]].
  exact (Hrvs g env mm el vl H).
Qed.

Theorem evalBounds_sound : forall fuel bel g env mm bnds,
  evalBounds_fn fuel bel g env mm = Ok bnds -> EvalBounds bel g env mm bnds.
Proof.
  intros fuel.
  induction fuel as [| f IH]; intros bel g env mm bnds H.
  - simpl in H. discriminate H.
  - destruct bel as [| [e1 e2] rest].
    + simpl in H. inversion H; subst.
      apply EvBnds_Nil.
    + simpl in H.
      revert H.
      destruct (eval_rv f g env mm e1) as [v1 | er out] eqn:E1;
        intro H; simpl in H;
        [ | discriminate H ].
      revert H.
      destruct (eval_rv f g env mm e2) as [v2 | er out] eqn:E2;
        intro H; simpl in H;
        [ | discriminate H ].
      destruct v1 as [z1 | r1 | bv1 | cc1 | b1 d1 | | ];
      destruct v2 as [z2 | r2 | bv2 | cc2 | b2 d2 | | ];
      try (simpl in H; discriminate H).
      simpl in H.
      revert H.
      destruct (evalBounds_fn f rest g env mm) as [b' | er out] eqn:Eb;
        intro H; simpl in H;
        [ | discriminate H ].
      inversion H; subst.
      apply (EvBnds_Cons e1 e2 rest g env mm z1 z2 b').
      * exact (eval_rv_sound f g env mm e1 _ E1).
      * exact (eval_rv_sound f g env mm e2 _ E2).
      * exact (IH rest g env mm b' Eb).
Qed.

Arguments copyIn_fn : simpl never.
Arguments matchRank_fn : simpl never.
Arguments dummyAttrsOK_fn : simpl never.
Arguments assocLoc_fn : simpl never.
Arguments notName_fn : simpl never.
Arguments ea_tail : simpl never.

Lemma ea_default_sound : forall f ex g env mm rest al,
  (if negb (notName_fn ex) then (fail ErrNoRule : res actlist)
   else bind (eval_rv f g env mm ex) (fun val =>
        Ok (actlist_Cons (act_Copy val) rest))) = Ok al ->
  exists v1, NotName ex /\ EvalRV ex g env mm v1 /\
             al = actlist_Cons (act_Copy v1) rest.
Proof.
  intros f ex g env mm rest al H.
  revert H.
  destruct (notName_fn ex) eqn:En; intro H; simpl in H.
  - revert H.
    destruct (eval_rv f g env mm ex) as [v1 | er out] eqn:Ev;
      intro H; simpl in H;
      [ | discriminate H ].
    inversion H; subst.
    exists v1.
    refine (conj _ (conj _ _)).
    + apply NotName_fn_iff. exact En.
    + exact (eval_rv_sound f g env mm ex v1 Ev).
    + reflexivity.
  - discriminate H.
Qed.

Ltac copy_default H Ec IH Er al :=
  revert H;
  match goal with
  | |- context [notName_fn ?x] => destruct (notName_fn x) eqn:?
  end;
  intro H; try simpl in H;
  [ revert H;
    match goal with
    | |- context [eval_rv ?a ?b ?c ?d ?x] =>
        destruct (eval_rv a b c d x) as [v1 | er out] eqn:?
    end;
    intro H; try simpl in H;
    [ inversion H; subst;
      eapply EvAct_CopyExpr;
      [ apply CopyInP_fn_iff; exact Ec
      | apply NotName_fn_iff; assumption
      | eapply eval_rv_sound; eassumption
      | exact (IH _ _ _ _ _ _ Er) ]
    | discriminate H ]
  | discriminate H ].

Theorem evalActuals_sound : forall fuel pl el g env mm al,
  evalActuals_fn fuel pl el g env mm = Ok al -> EvalActuals pl el g env mm al.
Proof.
  intros fuel.
  induction fuel as [| f IH]; intros pl el g env mm al H.
  - simpl in H. discriminate H.
  - destruct pl as [| p prest]; destruct el as [| ex erest].
    + simpl in H. inversion H; subst. apply EvAct_Nil.
    + simpl in H. discriminate H.
    + simpl in H. discriminate H.
    + rewrite evalActuals_cons_eq in H.
      revert H.
      destruct (evalActuals_fn f prest erest g env mm) as [rest | er out] eqn:Er;
        intro H; simpl in H;
        [ | discriminate H ].
      unfold ea_tail in H.
      revert H.
      destruct (copyIn_fn p) eqn:Ec; intro H.
      * try cbv beta iota zeta in H.
        destruct ex as [v0 | [var | var idxs] | op e1 | e1 op e2].
        all: try cbv beta iota zeta in H.
        -- copy_default H Ec IH Er al.
        -- revert H.
           destruct (lookupL_fn env var) as [loc | ] eqn:El;
             intro H; simpl in H;
             [ | discriminate H ].
           revert H.
           destruct (matchRank_fn osh_None mm loc (expr_LVal (lv_Var var))) eqn:Em;
             intro H; simpl in H;
             [ | discriminate H ].
           revert H.
           destruct (eval_rv f g env mm (expr_LVal (lv_Var var)))
             as [val | er out] eqn:Ev;
             intro H; simpl in H;
             [ | discriminate H ].
           inversion H; subst.
           apply (EvAct_CopyName p prest var erest g env mm val rest loc).
           ++ apply CopyInP_fn_iff. exact Ec.
           ++ apply LookupL_fn_iff. exact El.
           ++ apply MatchRank_fn_iff. exact Em.
           ++ exact (eval_rv_sound f g env mm _ _ Ev).
           ++ exact (IH _ _ _ _ _ _ Er).
        -- copy_default H Ec IH Er al.
        -- copy_default H Ec IH Er al.
        -- copy_default H Ec IH Er al.
      * try cbv beta iota zeta in H.
        destruct ex as [v0 | lvx | op e1 | e1 op e2].
        all: try cbv beta iota zeta in H.
        -- discriminate H.
        -- destruct p as [md ty ats sh y].
           try cbv beta iota zeta in H.
           revert H.
           destruct (eval_lv f g env mm lvx) as [loc0 | er out] eqn:E0;
             intro H; simpl in H;
             [ | discriminate H ].
           revert H.
           destruct (matchRank_fn sh mm loc0 (expr_LVal lvx)) eqn:Em;
             intro H; simpl in H;
             [ | discriminate H ].
           revert H.
           destruct (dummyAttrsOK_fn (param_Param md ty ats sh y) mm loc0) eqn:Ed;
             intro H; simpl in H;
             [ | discriminate H ].
           revert H.
           destruct (assocLoc_fn (param_Param md ty ats sh y) mm loc0)
             as [loc | er out] eqn:Ea;
             intro H; simpl in H;
             [ | discriminate H ].
           inversion H; subst.
           apply (EvAct_Alias md ty ats sh y prest lvx erest g env mm loc0 loc rest).
           ++ apply NotCopyInP_fn_iff. exact Ec.
           ++ exact (eval_lv_sound f g env mm lvx loc0 E0).
           ++ apply MatchRank_fn_iff. exact Em.
           ++ apply DummyAttrs_fn_iff. exact Ed.
           ++ apply AssocLoc_fn_iff. exact Ea.
           ++ exact (IH _ _ _ _ _ _ Er).
        -- discriminate H.
        -- discriminate H.
Qed.

Arguments allocScalar_fn : simpl never.
Arguments lockIn_fn : simpl never.
Arguments arrayStore_fn : simpl never.

Lemma bindHead_inv : forall var loc r l1 l2 s' m',
  bindHead var loc r = Ok (l1, l2, s', m') ->
  exists l1', l1 = L_Bind l1' var loc /\ r = Ok (l1', l2, s', m').
Proof.
  intros var loc r l1 l2 s' m' H.
  destruct r as [[[[a b0] c] d] | er out]; unfold bindHead in H; simpl in H.
  - inversion H; subst.
    exists a.
    split; reflexivity.
  - discriminate H.
Qed.

Arguments bindHead : simpl never.

Lemma in_alias_collapse : forall ty ats sh var prest l0 bid off arest sm mm,
  attrIn_fn attr_Pointer ats = true \/
  (attrIn_fn attr_Pointer ats = false /\ attrIn_fn attr_Allocatable ats = true) ->
  bindRest_fn (paramlist_Cons (param_Param m_In ty ats sh var) prest)
              (actlist_Cons (act_Alias l0 (ell_Loc bid off)) arest) sm mm
  = bindRest_fn (paramlist_Cons (param_Param m_In ty ats (osh_Deferred 0) var) prest)
              (actlist_Cons (act_Alias l0 (ell_Loc bid off)) arest) sm mm.
Proof.
  intros ty ats sh var prest l0 bid off arest sm mm [Hp | [Hp Ha]];
    destruct sh as [bel | nn | ]; simpl; rewrite Hp; try rewrite Ha; reflexivity.
Qed.

Theorem bindRest_sound : forall pl al sm mm l1 l2 sm' mm',
  bindRest_fn pl al sm mm = Ok (l1, l2, sm', mm') ->
  BindRest pl al sm mm l1 l2 sm' mm'.
Proof.
  intros pl.
  induction pl as [| p prest IH]; intros al sm mm l1 l2 sm' mm' H.
  - destruct al as [| a arest]; simpl in H.
    + inversion H; subst.
      apply BindR_Empty.
    + discriminate H.
  - destruct al as [| a arest].
    + destruct p as [md ty ats sh var].
      simpl in H. discriminate H.
    + destruct p as [md ty ats sh var].
      destruct md.
      * destruct a as [val | l0 loc].
        -- destruct sh as [bel | nn | ].
           ++ simpl in H. discriminate H.
           ++ simpl in H. discriminate H.
           ++ simpl in H.
              try unfold allocScalar_fn in H.
              cbv zeta iota beta in H.
              revert H.
              match goal with
              | |- context [store_fn ?a ?b ?c] =>
                  destruct (store_fn a b c) as [m2 | er out] eqn:Es
              end;
                intro H; simpl in H; [ | discriminate H ].
              revert H.
              match goal with
              | |- context [lock_fn ?a ?b] =>
                  destruct (lock_fn a b) as [m3 | er out] eqn:El
              end;
                intro H; simpl in H; [ | discriminate H ].
              revert H.
              destruct (bindRest_fn prest arest sm m3)
                as [[[[a1 a2] a3] a4] | er out] eqn:Er;
                intro H; simpl in H; [ | discriminate H ].
              inversion H; subst.
              eapply (BindR_InCopy ty ats var prest val arest sm mm
                        _ (freshBlock mm) 0 _ _ _ _ m2 m3).
              ** apply AllocScalar_fn_iff. reflexivity.
              ** reflexivity.
              ** apply Store_fn_iff. exact Es.
              ** apply Lock_fn_iff. exact El.
              ** exact (IH _ _ _ _ _ _ _ Er).
        -- destruct loc as [bid off].
           destruct (attrIn_fn attr_Pointer ats) eqn:Ep.
           ++ rewrite (in_alias_collapse ty ats sh var prest l0 bid off arest sm mm
                         (or_introl Ep)) in H.
              simpl in H.
              rewrite Ep in H.
              try simpl in H.
              revert H.
              destruct (lockIn_fn sm mm bid) as [[s1 m1] | er out] eqn:Elk;
                intro H; simpl in H; [ | discriminate H ].
              destruct (bindHead_inv _ _ _ _ _ _ _ H) as [l1' [Hl1 Hr]].
              subst l1.
              apply (BindR_InPtr ty ats _ var prest l0 bid off arest sm mm
                       l1' l2 sm' mm' s1 m1).
              ** apply AttrIn_fn_iff. exact Ep.
              ** apply LockIn_fn_iff. exact Elk.
              ** exact (IH _ _ _ _ _ _ _ Hr).
           ++ destruct (attrIn_fn attr_Allocatable ats) eqn:Ea.
              ** rewrite (in_alias_collapse ty ats sh var prest l0 bid off arest sm mm
                            (or_intror (conj Ep Ea))) in H.
                 simpl in H.
                 rewrite Ep in H.
                 rewrite Ea in H.
                 try simpl in H.
                 revert H.
                 destruct (load_fn mm (ell_Loc bid off)) as [w | er out] eqn:Eld;
                   intro H; try simpl in H; [ | discriminate H ].
                 destruct w as [z5 | r5 | bv5 | cc5 | b' d' | | ];
                   try (simpl in H; discriminate H).
                 --- simpl in H.
                     revert H.
                     destruct (Nat.eqb d' 0) eqn:Ed;
                       intro H; try simpl in H; [ | discriminate H ].
                     revert H.
                     destruct (lockIn_fn sm mm bid) as [[s1 m1] | er out] eqn:Elk1;
                       intro H; simpl in H; [ | discriminate H ].
                     revert H.
                     destruct (lockIn_fn s1 m1 b') as [[s2 m2] | er out] eqn:Elk2;
                       intro H; simpl in H; [ | discriminate H ].
                     destruct (bindHead_inv _ _ _ _ _ _ _ H) as [l1' [Hl1 Hr]].
                     subst l1.
                     apply (BindR_InAllocRef ty ats _ var prest l0 bid off arest sm mm
                              l1' l2 sm' mm' b' d' s1 m1 s2 m2).
                     +++ apply AttrIn_fn_iff. exact Ea.
                     +++ apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ep.
                     +++ apply Load_fn_iff. exact Eld.
                     +++ apply Nat.eqb_eq. exact Ed.
                     +++ apply LockIn_fn_iff. exact Elk1.
                     +++ apply LockIn_fn_iff. exact Elk2.
                     +++ exact (IH _ _ _ _ _ _ _ Hr).
                 --- simpl in H.
                     revert H.
                     destruct (lockIn_fn sm mm bid) as [[s1 m1] | er out] eqn:Elk1;
                       intro H; simpl in H; [ | discriminate H ].
                     destruct (bindHead_inv _ _ _ _ _ _ _ H) as [l1' [Hl1 Hr]].
                     subst l1.
                     apply (BindR_InAllocNull ty ats _ var prest l0 bid off arest sm mm
                              l1' l2 sm' mm' s1 m1).
                     +++ apply AttrIn_fn_iff. exact Ea.
                     +++ apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ep.
                     +++ apply Load_fn_iff. exact Eld.
                     +++ apply LockIn_fn_iff. exact Elk1.
                     +++ exact (IH _ _ _ _ _ _ _ Hr).
              ** destruct sh as [bel | nn | ].
                 --- simpl in H.
                     rewrite Ep in H.
                     rewrite Ea in H.
                     try simpl in H.
                     discriminate H.
                 --- simpl in H.
                     rewrite Ep in H.
                     rewrite Ea in H.
                     try simpl in H.
                     revert H.
                     destruct (lockIn_fn sm mm bid) as [[s1 m1] | er out] eqn:Elk;
                       intro H; simpl in H; [ | discriminate H ].
                     destruct (bindHead_inv _ _ _ _ _ _ _ H) as [l1' [Hl1 Hr]].
                     subst l1.
                     apply (BindR_InArr ty ats nn var prest l0 bid off arest sm mm
                              l1' l2 sm' mm' s1 m1).
                     +++ apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ep.
                     +++ apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ea.
                     +++ apply LockIn_fn_iff. exact Elk.
                     +++ exact (IH _ _ _ _ _ _ _ Hr).
                 --- simpl in H.
                     rewrite Ep in H.
                     rewrite Ea in H.
                     try simpl in H.
                     discriminate H.
      * destruct a as [val | l0 loc].
        -- simpl in H. discriminate H.
        -- destruct loc as [bid off].
           simpl in H.
           revert H.
           destruct (attrIn_fn attr_Pointer ats) eqn:Ep;
             intro H; try simpl in H.
           ++ revert H.
              destruct (store_fn mm (ell_Loc bid off) v_VUndef) as [m1 | er out] eqn:Es;
                intro H; simpl in H; [ | discriminate H ].
              destruct (bindHead_inv _ _ _ _ _ _ _ H) as [l1' [Hl1 Hr]].
              subst l1.
              apply (BindR_OutPtr ty ats sh var prest l0 (ell_Loc bid off) arest sm mm
                       l1' l2 sm' mm' m1).
              ** apply AttrIn_fn_iff. exact Ep.
              ** apply Store_fn_iff. exact Es.
              ** exact (IH _ _ _ _ _ _ _ Hr).
           ++ revert H.
              destruct (attrIn_fn attr_Allocatable ats) eqn:Ea;
                intro H; try simpl in H.
              ** revert H.
                 destruct (load_fn mm (ell_Loc bid off)) as [w | er out] eqn:Eld;
                   intro H; try simpl in H; [ | discriminate H ].
                 destruct w as [z5 | r5 | bv5 | cc5 | b' d' | | ];
                   try (simpl in H; discriminate H).
                 --- simpl in H.
                     revert H.
                     destruct (Nat.eqb d' 0) eqn:Ed;
                       intro H; try simpl in H; [ | discriminate H ].
                     revert H.
                     destruct (dealloc_fn mm b') as [m1 | er out] eqn:Edl;
                       intro H; simpl in H; [ | discriminate H ].
                     revert H.
                     destruct (store_fn m1 (ell_Loc bid off) v_VNull) as [m2 | er out]
                       eqn:Es;
                       intro H; simpl in H; [ | discriminate H ].
                     destruct (bindHead_inv _ _ _ _ _ _ _ H) as [l1' [Hl1 Hr]].
                     subst l1.
                     apply (BindR_OutAllocRef ty ats sh var prest l0 bid off arest sm mm
                              l1' l2 sm' mm' b' d' m1 m2).
                     +++ apply AttrIn_fn_iff. exact Ea.
                     +++ apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ep.
                     +++ apply Load_fn_iff. exact Eld.
                     +++ apply Nat.eqb_eq. exact Ed.
                     +++ apply Dealloc_fn_iff. exact Edl.
                     +++ apply Store_fn_iff. exact Es.
                     +++ exact (IH _ _ _ _ _ _ _ Hr).
                 --- simpl in H.
                     destruct (bindHead_inv _ _ _ _ _ _ _ H) as [l1' [Hl1 Hr]].
                     subst l1.
                     apply (BindR_OutAllocNull ty ats sh var prest l0 bid off arest sm mm
                              l1' l2 sm' mm').
                     +++ apply AttrIn_fn_iff. exact Ea.
                     +++ apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ep.
                     +++ apply Load_fn_iff. exact Eld.
                     +++ exact (IH _ _ _ _ _ _ _ Hr).
              ** destruct sh as [bel | nn | ].
                 --- simpl in H. discriminate H.
                 --- simpl in H.
                     revert H.
                     destruct (lookupRank_fn mm bid) as [rk | ] eqn:Er;
                       intro H; simpl in H; [ | discriminate H ].
                     revert H.
                     destruct (Nat.ltb rk 1) eqn:Elt;
                       intro H; try simpl in H; [ discriminate H | ].
                     revert H.
                     destruct (lookupMeta_fn mm bid) as [mt | ] eqn:Em;
                       intro H; simpl in H; [ | discriminate H ].
                     destruct mt as [kd1 ats1 bnds1 ty1 rk1 mu1].
                     simpl in H.
                     pose proof (lookupRank_meta _ _ _ _ _ _ _ _ _ Er Em) as Hrk.
                     subst rk1.
                     revert H.
                     destruct (arrayStore_fn mm bid 0 (undefVals_fn (bplSize_fn bnds1)))
                       as [m1 | er out] eqn:Eas;
                       intro H; simpl in H; [ | discriminate H ].
                     destruct (bindHead_inv _ _ _ _ _ _ _ H) as [l1' [Hl1 Hr]].
                     subst l1.
                     apply (BindR_OutPlainArr ty ats nn var prest l0 bid off arest sm mm
                              l1' l2 sm' mm' rk kd1 ats1 bnds1 ty1 mu1
                              (bplSize_fn bnds1) (undefVals_fn (bplSize_fn bnds1)) 0 m1).
                     +++ apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ep.
                     +++ apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ea.
                     +++ apply LookupRank_fn_iff. exact Er.
                     +++ apply ltb1_false_ge. exact Elt.
                     +++ apply LookupMeta_fn_iff. exact Em.
                     +++ apply bplSize_spec.
                     +++ apply UndefVals_fn_iff. reflexivity.
                     +++ reflexivity.
                     +++ apply Arraystore_fn_iff. exact Eas.
                     +++ exact (IH _ _ _ _ _ _ _ Hr).
                 --- simpl in H.
                     revert H.
                     destruct (store_fn mm (ell_Loc bid off) v_VUndef) as [m1 | er out]
                       eqn:Es;
                       intro H; simpl in H; [ | discriminate H ].
                     destruct (bindHead_inv _ _ _ _ _ _ _ H) as [l1' [Hl1 Hr]].
                     subst l1.
                     apply (BindR_OutPlainScl ty ats var prest l0 (ell_Loc bid off) arest
                              sm mm l1' l2 sm' mm' m1).
                     +++ apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ep.
                     +++ apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ea.
                     +++ apply Store_fn_iff. exact Es.
                     +++ exact (IH _ _ _ _ _ _ _ Hr).
      * destruct a as [val | l0 loc].
        -- simpl in H. discriminate H.
        -- simpl in H.
           destruct (bindHead_inv _ _ _ _ _ _ _ H) as [l1' [Hl1 Hr]].
           subst l1.
           destruct (attrIn_fn attr_Pointer ats) eqn:Ep.
           ++ apply (BindR_InOutPtr ty ats sh var prest l0 loc arest sm mm
                       l1' l2 sm' mm').
              ** apply AttrIn_fn_iff. exact Ep.
              ** exact (IH _ _ _ _ _ _ _ Hr).
           ++ destruct (attrIn_fn attr_Allocatable ats) eqn:Ea.
              ** apply (BindR_InOutAlloc ty ats sh var prest l0 loc arest sm mm
                          l1' l2 sm' mm').
                 --- apply AttrIn_fn_iff. exact Ea.
                 --- exact (IH _ _ _ _ _ _ _ Hr).
              ** apply (BindR_InOutPlain ty ats sh var prest l0 loc arest sm mm
                          l1' l2 sm' mm').
                 --- apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ep.
                 --- apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ea.
                 --- exact (IH _ _ _ _ _ _ _ Hr).
Qed.

Theorem bindParams_sound : forall fuel g env mm pl el l1 l2 sm mm',
  bindParams_fn fuel g env mm pl el = Ok (l1, l2, sm, mm') ->
  BindParams g env mm pl el l1 l2 sm mm'.
Proof.
  intros fuel g env mm pl el l1 l2 sm mm' H.
  unfold bindParams_fn in H.
  cbv zeta in H.
  revert H.
  destruct (evalActuals_fn fuel pl el g env mm) as [al | er out] eqn:Ea;
    intro H; try simpl in H;
    [ | discriminate H ].
  revert H.
  destruct (disjointArgs_fn pl el (actsToOells_fn al)) eqn:Ed;
    intro H; try simpl in H.
  - apply (BindP_Bind g env mm pl el l1 l2 sm mm' al (actsToOells_fn al)).
    + exact (evalActuals_sound _ _ _ _ _ _ _ Ea).
    + apply ActsToOells_fn_iff. reflexivity.
    + apply DisjointArgs_fn_iff. exact Ed.
    + exact (bindRest_sound _ _ _ _ _ _ _ _ H).
  - discriminate H.
Qed.

Arguments allocScalar_fn : simpl never.
Arguments alloc_fn : simpl never.
Arguments notInDomL_fn : simpl never.
Arguments setRank_fn : simpl never.
Arguments setAttrs_fn : simpl never.

Lemma CellUpdate_lookup : forall M0 b0 c0 M1,
  CellUpdate M0 b0 c0 M1 -> CellLookup M1 b0 c0.
Proof.
  intros M0 b0 c0 M1 H.
  induction H as [Mx bx cx cy | Mx bx' cx' bz cy My Hneq Hup IH].
  - apply CellLk_Hit.
  - apply CellLk_Skip; assumption.
Qed.

Lemma CellLookup_uniq : forall M0 b0 c1 c2,
  CellLookup M0 b0 c1 -> CellLookup M0 b0 c2 -> c1 = c2.
Proof.
  intros M0 b0 c1 c2 H1 H2.
  apply CellLookup_fn_iff in H1.
  apply CellLookup_fn_iff in H2.
  rewrite H1 in H2.
  injection H2 as H3.
  exact H3.
Qed.

Lemma store_meta : forall M0 b0 off v0 M1 mt mem0,
  Store M0 (ell_Loc b0 off) v0 M1 ->
  CellLookup M0 b0 (cell_Cell mt mem0) ->
  exists mem1, CellLookup M1 b0 (cell_Cell mt mem1).
Proof.
  intros M0 b0 off v0 M1 mt mem0 Hs Hc.
  inversion Hs; subst.
  match goal with
  | H1 : CellLookup _ _ (cell_Cell (meta_Meta _ _ _ _ _ _) _) |- _ =>
      pose proof (CellLookup_uniq _ _ _ _ Hc H1) as Heq;
      inversion Heq; subst
  end.
  exists mem'.
  exact (CellUpdate_lookup _ _ _ _ H11).
Qed.

Lemma allocScalar_fn_eq : forall mm kd ats ty mu,
  allocScalar_fn mm kd ats ty mu
  = (M_Bind mm (freshBlock mm)
       (cell_Cell (meta_Meta kd ats bpl_Nil ty 0 mut_True)
                  (mem_Bind mem_Empty 0 v_VUndef)),
     freshBlock mm).
Proof.
  intros. reflexivity.
Qed.

Lemma allocScalar_lookup : forall mm kd ats ty mu m1 bid,
  allocScalar_fn mm kd ats ty mu = (m1, bid) ->
  CellLookup m1 bid
    (cell_Cell (meta_Meta kd ats bpl_Nil ty 0 mut_True)
               (mem_Bind mem_Empty 0 v_VUndef)).
Proof.
  intros mm kd ats ty mu m1 bid H.
  rewrite allocScalar_fn_eq in H.
  injection H as H1 H2.
  subst m1. subst bid.
  apply CellLk_Hit.
Qed.

Lemma setRank_after_store : forall ats ty m2 bid rk m3 mem1,
  CellLookup m2 bid
    (cell_Cell (meta_Meta kind_Static ats bpl_Nil ty 0 mut_True) mem1) ->
  setRank_fn m2 bid rk = Ok m3 ->
  CellUpdate m2 bid
    (cell_Cell (meta_Meta kind_Static ats bpl_Nil ty rk mut_True) mem1) m3.
Proof.
  intros ats ty m2 bid rk m3 mem1 Hl Hs.
  apply setRank_fn_spec in Hs.
  destruct Hs as [kd [ats0 [bnds0 [ty0 [rk0 [mu0 [cm [Hc Hcu]]]]]]]].
  pose proof (CellLookup_uniq _ _ _ _ Hl Hc) as Heq.
  inversion Heq; subst.
  exact Hcu.
Qed.

Lemma init_var_none_eq : forall f ty ats var rest g env mm,
  initDecls_fn (Datatypes.S f)
    (decllist_Cons (decl_Var ty ats osh_None var) rest) g env mm
  = if negb (notInDomL_fn env var) then fail ErrNoRule
    else if attrIn_fn attr_Pointer ats then
      match allocScalar_fn mm kind_Static ats ty mut_True with
      | (m1, bid) =>
          bind (store_fn m1 (ell_Loc bid 0) v_VNull) (fun m2 =>
          initDecls_fn f rest g (L_Bind env var (ell_Loc bid 0)) m2)
      end
    else if attrIn_fn attr_Allocatable ats then
      match allocScalar_fn mm kind_Static ats ty mut_True with
      | (m1, bid) =>
          bind (store_fn m1 (ell_Loc bid 0) v_VNull) (fun m2 =>
          initDecls_fn f rest g (L_Bind env var (ell_Loc bid 0)) m2)
      end
    else if attrIn_fn attr_Parameter ats then fail ErrNoRule
    else
      match allocScalar_fn mm kind_Static ats ty mut_True with
      | (m1, bid) =>
          initDecls_fn f rest g (L_Bind env var (ell_Loc bid 0)) m1
      end.
Proof.
  intros f ty ats var rest g env mm.
  first [ reflexivity | (destruct ty; reflexivity) ].
Qed.

Lemma init_var_def_eq : forall f ty ats rk var rest g env mm,
  initDecls_fn (Datatypes.S f)
    (decllist_Cons (decl_Var ty ats (osh_Deferred rk) var) rest) g env mm
  = if negb (notInDomL_fn env var) then fail ErrNoRule
    else if orb (attrIn_fn attr_Pointer ats) (attrIn_fn attr_Allocatable ats)
    then
      match allocScalar_fn mm kind_Static ats ty mut_True with
      | (m1, bid) =>
          bind (store_fn m1 (ell_Loc bid 0) v_VNull) (fun m2 =>
          bind (setRank_fn m2 bid rk) (fun m3 =>
          initDecls_fn f rest g (L_Bind env var (ell_Loc bid 0)) m3))
      end
    else fail ErrNoRule.
Proof.
  intros f ty ats rk var rest g env mm.
  first [ reflexivity | (destruct ty; reflexivity) ].
Qed.

Lemma init_var_arr_eq : forall f base ats bel var rest g env mm,
  initDecls_fn (Datatypes.S f)
    (decllist_Cons (decl_Var (tau_Arr base) ats (osh_Explicit bel) var) rest)
    g env mm
  = if negb (notInDomL_fn env var) then fail ErrNoRule
    else if orb (attrIn_fn attr_Pointer ats) (attrIn_fn attr_Allocatable ats)
    then fail ErrNoRule
    else
      bind (evalBounds_fn f bel g env mm) (fun bnds =>
      match alloc_fn mm kind_Static bnds base with
      | (m1, bid) =>
          bind (setAttrs_fn m1 bid ats) (fun m2 =>
          initDecls_fn f rest g (L_Bind env var (ell_Loc bid 0)) m2)
      end).
Proof.
  intros. reflexivity.
Qed.

Lemma init_withparam_eq : forall f ty ats var ex rest g env mm,
  initDecls_fn (Datatypes.S f)
    (decllist_Cons (decl_WithParam ty ats osh_None var ex) rest) g env mm
  = if negb (notInDomL_fn env var) then fail ErrNoRule
    else
      match allocScalar_fn mm kind_Static attrset_Nil ty mut_True with
      | (m1, bid) =>
          bind (eval_rv f g env m1 ex) (fun val =>
          bind (store_fn m1 (ell_Loc bid 0) val) (fun m2 =>
          bind (setAttrs_fn m2 bid ats) (fun m3 =>
          if attrIn_fn attr_Parameter ats then
            bind (lock_fn m3 bid) (fun m4 =>
            initDecls_fn f rest g (L_Bind env var (ell_Loc bid 0)) m4)
          else initDecls_fn f rest g (L_Bind env var (ell_Loc bid 0)) m3)))
      end.
Proof.
  intros f ty ats var ex rest g env mm.
  first [ reflexivity | (destruct ty; reflexivity) ].
Qed.

Lemma alloc_fn_eq : forall mm kd bnds base,
  alloc_fn mm kd bnds base
  = (M_Bind mm (freshBlock mm)
       (cell_Cell (meta_Meta kd attrset_Nil bnds (tau_Arr base)
                    (bplRank_fn bnds) mut_True)
                  (undefMem (bplSize_fn bnds))),
     freshBlock mm).
Proof.
  intros. reflexivity.
Qed.

Lemma allocScalar_inv : forall mm kd ats ty mu m1 bid,
  allocScalar_fn mm kd ats ty mu = (m1, bid) ->
  m1 = M_Bind mm (freshBlock mm)
         (cell_Cell (meta_Meta kd ats bpl_Nil ty 0 mut_True)
                    (mem_Bind mem_Empty 0 v_VUndef))
  /\ bid = freshBlock mm.
Proof.
  intros mm kd ats ty mu m1 bid H.
  rewrite allocScalar_fn_eq in H.
  injection H as H1 H2.
  split; [ symmetry; exact H1 | symmetry; exact H2 ].
Qed.

Ltac fix_alloc Eas :=
  let E1 := fresh "E1" in
  let E2 := fresh "E2" in
  destruct (allocScalar_inv _ _ _ _ _ _ _ Eas) as [E1 E2];
  try rewrite <- E1;
  try rewrite <- E2.

Theorem initDecls_sound : forall fuel dl g env mm env' mm',
  initDecls_fn fuel dl g env mm = Ok (env', mm') ->
  InitDecls dl g env mm env' mm'.
Proof.
  intros fuel.
  induction fuel as [| f IH]; intros dl g env mm env' mm' H.
  - simpl in H. discriminate H.
  - destruct dl as [| d rest].
    + simpl in H. inversion H; subst. apply InitD_Empty.
    + destruct d as [ty ats sh var | ty ats sh var ex].
      * destruct sh as [bel | rk | ].
        -- destruct ty as [B1 | B1 | B1 | B1].
           ++ simpl in H. discriminate H.
           ++ rewrite init_var_arr_eq in H.
              revert H.
              destruct (notInDomL_fn env var) eqn:En; intro H; simpl in H;
                [ | discriminate H ].
              revert H.
              destruct (orb (attrIn_fn attr_Pointer ats)
                            (attrIn_fn attr_Allocatable ats)) eqn:Eo;
                intro H; simpl in H; [ discriminate H | ].
              apply Bool.orb_false_iff in Eo.
              destruct Eo as [Ep Eal].
              revert H.
              destruct (evalBounds_fn f bel g env mm) as [bnds | er out] eqn:Eb;
                intro H; simpl in H; [ | discriminate H ].
              revert H.
              try rewrite alloc_fn_eq.
              cbv iota beta zeta.
              match goal with
              | |- context [setAttrs_fn ?a ?b ?c] =>
                  destruct (setAttrs_fn a b c) as [m2 | er out] eqn:Esa
              end;
                intro H; simpl in H; [ | discriminate H ].
              eapply (InitD_Array B1 ats bel var rest g env mm env' mm'
                        bnds _ (freshBlock mm) m2 0).
              ** apply NotInDomL_fn_iff. exact En.
              ** apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ep.
              ** apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Eal.
              ** exact (evalBounds_sound _ _ _ _ _ _ Eb).
              ** apply Alloc_fn_iff. reflexivity.
              ** apply SetAttrs_fn_iff. exact Esa.
              ** reflexivity.
              ** exact (IH _ _ _ _ _ _ H).
           ++ simpl in H. discriminate H.
           ++ simpl in H. discriminate H.
        -- rewrite init_var_def_eq in H.
           revert H.
           destruct (notInDomL_fn env var) eqn:En; intro H; simpl in H;
             [ | discriminate H ].
           revert H.
           destruct (orb (attrIn_fn attr_Pointer ats)
                         (attrIn_fn attr_Allocatable ats)) eqn:Eo;
             intro H; simpl in H; [ | discriminate H ].
           revert H.
           try rewrite allocScalar_fn_eq.
           cbv iota beta zeta.
           match goal with
           | |- context [store_fn ?a ?b ?c] =>
               destruct (store_fn a b c) as [m2 | er out] eqn:Es
           end;
             intro H; simpl in H; [ | discriminate H ].
           revert H.
           match goal with
           | |- context [setRank_fn ?a ?b ?c] =>
               destruct (setRank_fn a b c) as [m3 | er out] eqn:Esr
           end;
             intro H; simpl in H; [ | discriminate H ].
           pose proof (allocScalar_lookup _ _ _ _ _ _ _
                         (allocScalar_fn_eq mm kind_Static ats ty mut_True)) as Hla.
           pose proof (proj2 (Store_fn_iff _ _ _ _) Es) as Hst.
           destruct (store_meta _ _ _ _ _ _ _ Hst Hla) as [mem1 Hlk].
           pose proof (setRank_after_store _ _ _ _ _ _ _ Hlk Esr) as Hcu.
           apply Bool.orb_true_iff in Eo.
           destruct Eo as [Ep | Eal].
           ++ eapply (InitD_PointerArr ty ats rk var rest g env mm env' mm'
                        _ (freshBlock mm) 0 m2 kind_Static bpl_Nil 0 mut_True
                        mem1 m3).
              ** apply NotInDomL_fn_iff. exact En.
              ** apply AttrIn_fn_iff. exact Ep.
              ** apply AllocScalar_fn_iff. reflexivity.
              ** reflexivity.
              ** exact Hst.
              ** exact Hlk.
              ** exact Hcu.
              ** exact (IH _ _ _ _ _ _ H).
           ++ eapply (InitD_AllocArray ty ats rk var rest g env mm env' mm'
                        _ (freshBlock mm) 0 m2 kind_Static bpl_Nil 0 mut_True
                        mem1 m3).
              ** apply NotInDomL_fn_iff. exact En.
              ** apply AttrIn_fn_iff. exact Eal.
              ** apply AllocScalar_fn_iff. reflexivity.
              ** reflexivity.
              ** exact Hst.
              ** exact Hlk.
              ** exact Hcu.
              ** exact (IH _ _ _ _ _ _ H).
        -- rewrite init_var_none_eq in H.
           revert H.
           destruct (notInDomL_fn env var) eqn:En; intro H; simpl in H;
             [ | discriminate H ].
           revert H.
           destruct (attrIn_fn attr_Pointer ats) eqn:Ep; intro H; simpl in H.
           ++ revert H.
              try rewrite allocScalar_fn_eq.
              cbv iota beta zeta.
              match goal with
              | |- context [store_fn ?a ?b ?c] =>
                  destruct (store_fn a b c) as [m2 | er out] eqn:Es
              end;
                intro H; simpl in H; [ | discriminate H ].
              eapply (InitD_Pointer ty ats var rest g env mm env' mm'
                        _ (freshBlock mm) 0 m2).
              ** apply NotInDomL_fn_iff. exact En.
              ** apply AttrIn_fn_iff. exact Ep.
              ** apply AllocScalar_fn_iff. reflexivity.
              ** reflexivity.
              ** apply Store_fn_iff. exact Es.
              ** exact (IH _ _ _ _ _ _ H).
           ++ revert H.
              destruct (attrIn_fn attr_Allocatable ats) eqn:Eal;
                intro H; simpl in H.
              ** revert H.
                 try rewrite allocScalar_fn_eq.
                 cbv iota beta zeta.
                 match goal with
                 | |- context [store_fn ?a ?b ?c] =>
                     destruct (store_fn a b c) as [m2 | er out] eqn:Es
                 end;
                   intro H; simpl in H; [ | discriminate H ].
                 eapply (InitD_AllocScalar ty ats var rest g env mm env' mm'
                           _ (freshBlock mm) 0 m2).
                 --- apply NotInDomL_fn_iff. exact En.
                 --- apply AttrIn_fn_iff. exact Eal.
                 --- apply AllocScalar_fn_iff. reflexivity.
                 --- reflexivity.
                 --- apply Store_fn_iff. exact Es.
                 --- exact (IH _ _ _ _ _ _ H).
              ** revert H.
                 destruct (attrIn_fn attr_Parameter ats) eqn:Epar;
                   intro H; simpl in H; [ discriminate H | ].
                 revert H.
                 try rewrite allocScalar_fn_eq.
                 cbv iota beta zeta.
                 intro H.
                 eapply (InitD_Scalar ty ats var rest g env mm env' mm'
                           _ (freshBlock mm) 0).
                 --- apply NotInDomL_fn_iff. exact En.
                 --- apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ep.
                 --- apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Eal.
                 --- apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Epar.
                 --- apply AllocScalar_fn_iff. reflexivity.
                 --- reflexivity.
                 --- exact (IH _ _ _ _ _ _ H).
      * destruct sh as [bel | rk | ].
        -- destruct ty; simpl in H; discriminate H.
        -- destruct ty; simpl in H; discriminate H.
        -- rewrite init_withparam_eq in H.
           revert H.
           destruct (notInDomL_fn env var) eqn:En; intro H; simpl in H;
             [ | discriminate H ].
           revert H.
           try rewrite allocScalar_fn_eq.
           cbv iota beta zeta.
           match goal with
           | |- context [eval_rv ?a ?b ?c ?d ?x] =>
               destruct (eval_rv a b c d x) as [val | er out] eqn:Ev
           end;
             intro H; simpl in H; [ | discriminate H ].
           revert H.
           match goal with
           | |- context [store_fn ?a ?b ?c] =>
               destruct (store_fn a b c) as [m2 | er out] eqn:Es
           end;
             intro H; simpl in H; [ | discriminate H ].
           revert H.
           match goal with
           | |- context [setAttrs_fn ?a ?b ?c] =>
               destruct (setAttrs_fn a b c) as [m3 | er out] eqn:Esa
           end;
             intro H; simpl in H; [ | discriminate H ].
           revert H.
           try destruct (attrIn_fn attr_Parameter ats) eqn:Epar;
             intro H; simpl in H.
           ++ revert H.
              destruct (lock_fn m3 (freshBlock mm)) as [m4 | er out] eqn:El;
                intro H; simpl in H; [ | discriminate H ].
              eapply (InitD_VarInitParam ty ats var ex rest g env mm env' mm'
                        _ (freshBlock mm) 0 val m2 m3 m4).
              ** apply NotInDomL_fn_iff. exact En.
              ** apply AttrIn_fn_iff. exact Epar.
              ** apply AllocScalar_fn_iff. reflexivity.
              ** reflexivity.
              ** exact (eval_rv_sound _ _ _ _ _ _ Ev).
              ** apply Store_fn_iff. exact Es.
              ** apply SetAttrs_fn_iff. exact Esa.
              ** apply Lock_fn_iff. exact El.
              ** exact (IH _ _ _ _ _ _ H).
           ++ eapply (InitD_VarInit ty ats var ex rest g env mm env' mm'
                        _ (freshBlock mm) 0 val m2 m3).
              ** apply NotInDomL_fn_iff. exact En.
              ** apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Epar.
              ** apply AllocScalar_fn_iff. reflexivity.
              ** reflexivity.
              ** exact (eval_rv_sound _ _ _ _ _ _ Ev).
              ** apply Store_fn_iff. exact Es.
              ** apply SetAttrs_fn_iff. exact Esa.
              ** exact (IH _ _ _ _ _ _ H).
Qed.

Axiom loopCond_spec : forall z1 z2 z3 bv,
  loopCond z1 z2 z3 = Some bv <-> loopCond_fn z1 z2 z3 = Ok bv.

Arguments scalarLhs_fn : simpl never.
Arguments tau_eqb : simpl never.
Arguments bindParams_fn : simpl never.
Arguments teardown_fn : simpl never.
Arguments setMut_fn : simpl never.

Lemma bind_Ok : forall (A B : Type) (r : res A) (k : A -> res B) (b : B),
  bind r k = Ok b -> exists a, r = Ok a /\ k a = Ok b.
Proof.
  intros A B r k b H.
  destruct r as [a | er out]; simpl in H.
  - exists a. split; [ reflexivity | exact H ].
  - discriminate H.
Qed.

Lemma ofOption_Ok : forall (A : Type) (e : err) (r : option A) (a : A),
  ofOption e r = Ok a -> r = Some a.
Proof.
  intros A e r a H.
  destruct r as [x |]; simpl in H.
  - inversion H; subst. reflexivity.
  - discriminate H.
Qed.

Lemma if_Ok : forall (A : Type) (c : bool) (X Y : res A) (a : A),
  (if c then X else Y) = Ok a ->
  (c = true /\ X = Ok a) \/ (c = false /\ Y = Ok a).
Proof.
  intros A c X Y a H.
  destruct c.
  - left. split; [ reflexivity | exact H ].
  - right. split; [ reflexivity | exact H ].
Qed.

Lemma fail_Ok : forall (A : Type) (e : err) (a : A),
  (fail e : res A) = Ok a -> False.
Proof.
  intros A e a H. unfold fail in H. discriminate H.
Qed.

Ltac pb H x E := apply bind_Ok in H; destruct H as [x [E H]]; try cbv beta in H.
Ltac po H x E := pb H x E; apply ofOption_Ok in E.
Ltac pi H E := apply if_Ok in H; destruct H as [[E H] | [E H]]; try cbv beta in H.
Ltac nf H := exfalso; exact (fail_Ok _ _ _ H).

Lemma B_eqb_eq : forall a b0, B_eqb a b0 = true -> a = b0.
Proof.
  intros a b0 H.
  destruct a; destruct b0; simpl in H; try discriminate H; try reflexivity.
  apply Nat.eqb_eq in H. subst. reflexivity.
Qed.

Lemma tau_eqb_eq : forall t1 t2, tau_eqb t1 t2 = true -> t1 = t2.
Proof.
  intros t1 t2 H.
  destruct t1; destruct t2; unfold tau_eqb in H; try discriminate H;
    apply B_eqb_eq in H; subst; reflexivity.
Qed.

Lemma run_step_eq : forall f g env mm bb, bb <> bl_Eps ->
  run_bl (Datatypes.S f) g env mm bb
  = (match step_bl f g env mm bb with
     | Err e out => Err e out
     | Ok (env1, m1, bb1, o1) =>
         match run_bl f g env1 m1 bb1 with
         | Ok (env2, m2, o2) => Ok (env2, m2, oappend_fn o1 o2)
         | Err e out => Err e (oappend_fn o1 out)
         end
     end).
Proof.
  intros f g env mm bb Hne.
  destruct bb; try reflexivity.
  exfalso. apply Hne. reflexivity.
Qed.

Lemma step_assign_general : forall f g env mm lv ex rest env' mm' bb' out,
  (forall x1 x2, lv = lv_Var x1 -> ex = expr_LVal (lv_Var x2) -> False) ->
  step_bl (Datatypes.S f) g env mm (bl_Stmt (s_Assign lv ex) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm (bl_Stmt (s_Assign lv ex) rest) env mm' bb' out.
Proof.
  intros f g env mm lv ex rest env' mm' bb' out Hnot H.
  destruct lv as [x1 | x1 idxs].
  - destruct ex as [v0 | lvx | op e1 | e1 op e2];
      try (destruct lvx as [x2 | x2 idxs2]);
      try (exfalso; exact (Hnot _ _ eq_refl eq_refl)).
    all: simpl in H.
    all: pb H loc0 E0.
    all: pb H val Ev.
    all: pb H loc Er.
    all: (pi H Ec; [ nf H | idtac ]).
    all: pb H m1 Es.
    all: (inversion H; subst; split; [ reflexivity | idtac ]).
    all: (destruct loc0 as [b0 d0]; destruct loc as [b1 d1]).
    all: (eapply Stmtbl_SAssign;
          [ eapply eval_lv_sound; exact E0
          | eapply eval_rv_sound; exact Ev
          | apply ResolveLoc_fn_iff; exact Er
          | apply ScalarLhs_fn_iff; apply Bool.negb_false_iff in Ec; exact Ec
          | apply Store_fn_iff; exact Es ]).
  - destruct ex as [v0 | lvx | op e1 | e1 op e2].
    all: simpl in H.
    all: pb H loc0 E0.
    all: pb H val Ev.
    all: pb H loc Er.
    all: try (pi H Ec; [ nf H | idtac ]).
    all: pb H m1 Es.
    all: (inversion H; subst; split; [ reflexivity | idtac ]).
    all: (destruct loc0 as [b0 d0]; destruct loc as [b1 d1]).
    all: (eapply Stmtbl_SAssign;
          [ eapply eval_lv_sound; exact E0
          | eapply eval_rv_sound; exact Ev
          | apply ResolveLoc_fn_iff; exact Er
          | apply SclLhs_Element
          | apply Store_fn_iff; exact Es ]).
Qed.

Lemma step_assign_special : forall f g env mm x1 x2 rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm
    (bl_Stmt (s_Assign (lv_Var x1) (expr_LVal (lv_Var x2))) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm
    (bl_Stmt (s_Assign (lv_Var x1) (expr_LVal (lv_Var x2))) rest)
    env mm' bb' out.
Proof.
  intros f g env mm x1 x2 rest env' mm' bb' out H.
  simpl in H.
  pb H locL E1. pb H locR E2. pb H locL' E3. pb H locR' E4.
  destruct locL as [bl0 dl0]. destruct locR as [br0 dr0].
  destruct locL' as [bL dL]. destruct locR' as [bR dR].
  simpl in H.
  po H rl Er1. po H rr Er2.
  pi H Ec.
  - apply Bool.andb_true_iff in Ec. destruct Ec as [Ec1 Ec2].
    apply Nat.eqb_eq in Ec2. subst rr.
    pb H m1 Ecp.
    inversion H; subst. split; [ reflexivity | ].
    eapply Stmtbl_SArrCopy.
    + eapply eval_lv_sound; exact E1.
    + eapply eval_lv_sound; exact E2.
    + apply ResolveLoc_fn_iff; exact E3.
    + apply ResolveLoc_fn_iff; exact E4.
    + apply LookupRank_fn_iff; exact Er1.
    + exact (proj1 (Nat.leb_le 1 rl) Ec1).
    + apply LookupRank_fn_iff; exact Er2.
    + apply CopyOut_fn_iff; exact Ecp.
  - pb H val Ev.
    pi H Ec2; [ nf H | ].
    pb H m1 Es.
    inversion H; subst. split; [ reflexivity | ].
    eapply Stmtbl_SAssign.
    + eapply eval_lv_sound; exact E1.
    + eapply eval_rv_sound; exact Ev.
    + apply ResolveLoc_fn_iff; exact E3.
    + apply ScalarLhs_fn_iff. apply Bool.negb_false_iff in Ec2. exact Ec2.
    + apply Store_fn_iff; exact Es.
Qed.

Lemma step_write_sound : forall f g env mm lv rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm (bl_Stmt (s_Write lv) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm (bl_Stmt (s_Write lv) rest) env mm' bb' out.
Proof.
  intros f g env mm lv rest env' mm' bb' out H.
  destruct lv as [var | var idxs]; simpl in H.
  - pb H loc0 E0. pb H loc Er.
    destruct loc0 as [b0 d0]. destruct loc as [bid off]. simpl in H.
    po H rk Ek.
    pi H Ec.
    + pi H Ec2; [ nf H | ].
      pb H vl Eal.
      inversion H; subst. split; [ reflexivity | ].
      apply Bool.negb_false_iff in Ec2.
      apply Nat.eqb_eq in Ec2.
      eapply Stmtbl_SWriteArr.
      * eapply eval_lv_sound; exact E0.
      * apply ResolveLoc_fn_iff; exact Er.
      * apply LookupRank_fn_iff; exact Ek.
      * exact (proj1 (Nat.leb_le 1 rk) Ec).
      * exact Ec2.
      * apply ArrayLoad_fn_iff; exact Eal.
      * apply VlistTrace_fn_iff; reflexivity.
    + pb H val Ev.
      inversion H; subst. split; [ reflexivity | ].
      eapply Stmtbl_SWrite.
      eapply eval_rv_sound; exact Ev.
  - pb H val Ev.
    inversion H; subst. split; [ reflexivity | ].
    eapply Stmtbl_SWrite.
    eapply eval_rv_sound; exact Ev.
Qed.

Lemma step_arrassign_sound : forall f g env mm var el rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm (bl_Stmt (s_ArrAssign var el) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm (bl_Stmt (s_ArrAssign var el) rest) env mm' bb' out.
Proof.
  intros f g env mm var el rest env' mm' bb' out H.
  simpl in H.
  pb H vl Evl. pb H loc0 E0. pb H loc Er.
  destruct loc0 as [b0 d0]. destruct loc as [bid off]. simpl in H.
  po H rk Ek.
  pi H Elt; [ nf H | ].
  pi H Eo; [ nf H | ].
  po H mt Em.
  destruct mt as [kd ats bnds ty rk0 mu]. simpl in H.
  pose proof (lookupRank_meta _ _ _ _ _ _ _ _ _ Ek Em) as Hrk.
  subst rk0.
  pi H El; [ nf H | ].
  pb H m1 Eas.
  inversion H; subst. split; [ reflexivity | ].
  eapply Stmtbl_SArrAssign.
  - eapply eval_rvs_sound; exact Evl.
  - eapply eval_lv_sound; exact E0.
  - apply ResolveLoc_fn_iff; exact Er.
  - apply LookupRank_fn_iff; exact Ek.
  - apply ltb1_false_ge; exact Elt.
  - apply Nat.eqb_eq. apply Bool.negb_false_iff. exact Eo.
  - apply LookupMeta_fn_iff; exact Em.
  - apply bplSize_spec.
  - apply VlistLen_fn_iff. apply Nat.eqb_eq. apply Bool.negb_false_iff. exact El.
  - apply Arraystore_fn_iff; exact Eas.
Qed.

Lemma step_ptrassign_sound : forall f g env mm lv1 lv2 rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm (bl_Stmt (s_PtrAssign lv1 lv2) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm (bl_Stmt (s_PtrAssign lv1 lv2) rest) env mm' bb' out.
Proof.
  intros f g env mm lv1 lv2 rest env' mm' bb' out H.
  simpl in H.
  pb H loc1 E1. pb H loc2 E2.
  destruct loc1 as [b1 d1]. destruct loc2 as [b2 d2]. simpl in H.
  po H ats Ea.
  pi H Ec; [ nf H | ].
  pb H val Eav. pb H m1 Es.
  inversion H; subst. split; [ reflexivity | ].
  eapply Stmtbl_SPtrAssign.
  - eapply eval_lv_sound; exact E1.
  - eapply eval_lv_sound; exact E2.
  - apply LookupAttrs_fn_iff; exact Ea.
  - apply AttrIn_fn_iff. apply attrNotIn_false_in. exact Ec.
  - apply Assocval_fn_iff; exact Eav.
  - apply Store_fn_iff; exact Es.
Qed.

Lemma step_if_sound : forall f g env mm cond th el rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm (bl_Stmt (s_If cond th el) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm (bl_Stmt (s_If cond th el) rest) env mm' bb' out.
Proof.
  intros f g env mm cond th el rest env' mm' bb' out H.
  simpl in H.
  pb H val Ev.
  destruct val as [z | r | bv | cc | b d | | ]; simpl in H; try discriminate H.
  destruct bv.
  - inversion H; subst. split; [ reflexivity | ].
    eapply Stmtbl_SIfTrue.
    + eapply eval_rv_sound; exact Ev.
    + reflexivity.
    + apply BlCat_fn_iff; reflexivity.
  - inversion H; subst. split; [ reflexivity | ].
    eapply Stmtbl_SIfFalse.
    + eapply eval_rv_sound; exact Ev.
    + reflexivity.
    + apply BlCat_fn_iff; reflexivity.
Qed.

Lemma step_do_sound : forall f g env mm var e1 e2 e3 body rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm (bl_Stmt (s_Do var e1 e2 e3 body) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm (bl_Stmt (s_Do var e1 e2 e3 body) rest) env mm' bb' out.
Proof.
  intros f g env mm var e1 e2 e3 body rest env' mm' bb' out H.
  simpl in H.
  pb H w1 Ev1. pb H w2 Ev2. pb H w3 Ev3.
  destruct w1 as [z1 | r1 | bv1 | cc1 | b1 d1 | | ];
    try (simpl in H; discriminate H).
  destruct w2 as [z2 | r2 | bv2 | cc2 | b2 d2 | | ];
    try (simpl in H; discriminate H).
  destruct w3 as [z3 | r3 | bv3 | cc3 | b3 d3 | | ];
    try (simpl in H; discriminate H).
  simpl in H.
  pb H go Eg. pb H loc0 E0. pb H loc Er.
  destruct loc0 as [b0 d0]. destruct loc as [bid off]. simpl in H.
  pi H Ego.
  - po H mt Em.
    destruct mt as [kd ats bnds ty rk mu0]. simpl in H.
    pb H m2 Es. pb H m3 El.
    inversion H; subst. split; [ reflexivity | ].
    eapply Stmtbl_SDoTrue.
    + eapply eval_rv_sound; exact Ev1.
    + eapply eval_rv_sound; exact Ev2.
    + eapply eval_rv_sound; exact Ev3.
    + apply loopCond_spec; exact Eg.
    + reflexivity.
    + eapply eval_lv_sound; exact E0.
    + apply ResolveLoc_fn_iff; exact Er.
    + apply LookupMeta_fn_iff; exact Em.
    + apply Store_fn_iff; exact Es.
    + apply Lock_fn_iff; exact El.
  - pb H m1 Es.
    inversion H; subst. split; [ reflexivity | ].
    eapply Stmtbl_SDoFalse.
    + eapply eval_rv_sound; exact Ev1.
    + eapply eval_rv_sound; exact Ev2.
    + eapply eval_rv_sound; exact Ev3.
    + apply loopCond_spec. exact Eg.
    + eapply eval_lv_sound; exact E0.
    + apply ResolveLoc_fn_iff; exact Er.
    + apply Store_fn_iff; exact Es.
Qed.

Lemma step_allocarray_sound : forall f g env mm var bel rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm (bl_Stmt (s_AllocateArray var bel) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm (bl_Stmt (s_AllocateArray var bel) rest) env mm' bb' out.
Proof.
  intros f g env mm var bel rest env' mm' bb' out H.
  simpl in H.
  pb H bnds Eb. pb H loc0 E0.
  destruct loc0 as [bid off]. simpl in H.
  po H ats Ea.
  pi H Ec; [ nf H | ].
  pb H st Eld.
  destruct st as [z | r | bv | cc | b d | | ]; simpl in H; try discriminate H.
  po H ty Et.
  destruct ty as [B1 | B1 | B1 | B1]; simpl in H; try discriminate H.
  po H rk Ek.
  pi H Elt; [ nf H | ].
  try rewrite alloc_fn_eq in H.
  try cbv iota beta zeta in H.
  pb H m2 Esa. pb H m3 Es.
  inversion H; subst. split; [ reflexivity | ].
  eapply Stmtbl_SAllocate.
  - eapply evalBounds_sound; exact Eb.
  - eapply eval_lv_sound; exact E0.
  - apply LookupAttrs_fn_iff; exact Ea.
  - apply AttrIn_fn_iff. apply attrNotIn_false_in. exact Ec.
  - apply Load_fn_iff; exact Eld.
  - apply LookupTau_fn_iff; exact Et.
  - apply LookupRank_fn_iff; exact Ek.
  - apply ltb1_false_ge; exact Elt.
  - apply Alloc_fn_iff; reflexivity.
  - apply RestrictTgt_fn_iff; reflexivity.
  - apply SetAttrs_fn_iff; exact Esa.
  - reflexivity.
  - apply Store_fn_iff; exact Es.
Qed.

Lemma step_allocscalar_sound : forall f g env mm var rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm (bl_Stmt (s_AllocateScalar var) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm (bl_Stmt (s_AllocateScalar var) rest) env mm' bb' out.
Proof.
  intros f g env mm var rest env' mm' bb' out H.
  simpl in H.
  pb H loc0 E0.
  destruct loc0 as [bid off]. simpl in H.
  po H ats Ea.
  pi H Ec; [ nf H | ].
  pb H st Eld.
  destruct st as [z | r | bv | cc | b d | | ]; simpl in H; try discriminate H.
  po H ty Et.
  destruct ty as [B1 | B1 | B1 | B1]; simpl in H; try discriminate H.
  po H rk Ek.
  pi H Enz; [ nf H | ].
  try rewrite allocScalar_fn_eq in H.
  try cbv iota beta zeta in H.
  pb H m3 Es.
  inversion H; subst. split; [ reflexivity | ].
  eapply Stmtbl_SAllocateScalar.
  - eapply eval_lv_sound; exact E0.
  - apply LookupAttrs_fn_iff; exact Ea.
  - apply AttrIn_fn_iff. apply attrNotIn_false_in. exact Ec.
  - apply Load_fn_iff; exact Eld.
  - apply LookupTau_fn_iff; exact Et.
  - apply LookupRank_fn_iff; exact Ek.
  - apply Nat.eqb_eq. apply Bool.negb_false_iff. exact Enz.
  - apply RestrictTgt_fn_iff; reflexivity.
  - apply AllocScalar_fn_iff; reflexivity.
  - reflexivity.
  - apply Store_fn_iff; exact Es.
Qed.

Lemma step_dealloc_sound : forall f g env mm var rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm (bl_Stmt (s_Deallocate var) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm (bl_Stmt (s_Deallocate var) rest) env mm' bb' out.
Proof.
  intros f g env mm var rest env' mm' bb' out H.
  simpl in H.
  pb H loc0 E0.
  destruct loc0 as [bid off]. simpl in H.
  po H ats Ea.
  pi H Ec; [ nf H | ].
  pb H st Eld.
  destruct st as [z | r | bv | cc | b' d' | | ]; simpl in H; try discriminate H.
  po H kd Ek.
  destruct kd; simpl in H; try discriminate H.
  pb H m1 Ed. pb H m2 Es.
  inversion H; subst. split; [ reflexivity | ].
  eapply Stmtbl_SDeallocate.
  - eapply eval_lv_sound; exact E0.
  - apply LookupAttrs_fn_iff; exact Ea.
  - apply AttrIn_fn_iff. apply attrNotIn_false_in. exact Ec.
  - apply Load_fn_iff; exact Eld.
  - apply LookupKind_fn_iff; exact Ek.
  - apply Dealloc_fn_iff; exact Ed.
  - apply Store_fn_iff; exact Es.
Qed.

Lemma step_call_sound : forall f g env mm sub args rest env' mm' bb' out,
  (forall g env mm bb env' mm' out,
     run_bl f g env mm bb = Ok (env', mm', out) ->
     env' = env /\ StmtblStar g env mm bb env mm' out) ->
  step_bl (Datatypes.S f) g env mm (bl_Stmt (s_Call sub args) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm (bl_Stmt (s_Call sub args) rest) env mm' bb' out.
Proof.
  intros f g env mm sub args rest env' mm' bb' out IHr H.
  simpl in H.
  po H fb Efb.
  destruct fb as [pl dl body]. simpl in H.
  pb H bres Ebp.
  destruct bres as [[[Lpar Lloc] sm] m0]. simpl in H.
  pb H idres Eid.
  destruct idres as [L' m1]. simpl in H.
  pb H rbody Erb.
  destruct rbody as [[env2 m2] oc]. simpl in H.
  pb H m' Etd.
  inversion H; subst.
  destruct (IHr _ _ _ _ _ _ _ Erb) as [E2 Hrun].
  subst env2.
  apply teardown_fn_iff in Etd.
  destruct Etd as [l3 [l4 [m3 [Hm [Hu [Hf Hl]]]]]].
  split; [ reflexivity | ].
  eapply Stmtbl_SCall.
  - apply LookupSub_fn_iff; exact Efb.
  - eapply bindParams_sound; exact Ebp.
  - eapply initDecls_sound; exact Eid.
  - exact Hrun.
  - exact Hm.
  - exact Hu.
  - exact Hf.
  - exact Hl.
Qed.

Lemma step_funcall_sound : forall f g env mm lv fn args rest env' mm' bb' out,
  (forall g env mm bb env' mm' out,
     run_bl f g env mm bb = Ok (env', mm', out) ->
     env' = env /\ StmtblStar g env mm bb env mm' out) ->
  step_bl (Datatypes.S f) g env mm (bl_Stmt (s_FunCall lv fn args) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm (bl_Stmt (s_FunCall lv fn args) rest) env mm' bb' out.
Proof.
  intros f g env mm lv fn args rest env' mm' bb' out IHr H.
  simpl in H.
  po H fdef Efd.
  destruct fdef as [ty [pl dl body]]. simpl in H.
  pb H bres Ebp.
  destruct bres as [[[Lpar Lloc] sm] m0]. simpl in H.
  pb H idres Eid.
  destruct idres as [L' m1]. simpl in H.
  po H floc Efl.
  destruct floc as [bf df]. simpl in H.
  pi H Edf; [ nf H | ].
  po H ats Eat.
  pi H Eptr; [ nf H | ].
  po H tyf Etf.
  pi H Etq; [ nf H | ].
  pb H loc0 E0.
  destruct loc0 as [b_5 d_5].
  pb H locd Er.
  destruct locd as [bd dd]. simpl in H.
  po H tyd Etd.
  pi H Etq2; [ nf H | ].
  pb H rbody Erb.
  destruct rbody as [[env2 m2] oc]. simpl in H.
  pb H mc Ecp.
  pb H m' Etr.
  inversion H; subst.
  destruct (IHr _ _ _ _ _ _ _ Erb) as [E2 Hrun].
  subst env2.
  apply teardown_fn_iff in Etr.
  destruct Etr as [l3 [l4 [m4 [Hm [Hu [Hf Hl]]]]]].
  apply Bool.negb_false_iff in Etq. apply tau_eqb_eq in Etq. subst tyf.
  apply Bool.negb_false_iff in Etq2. apply tau_eqb_eq in Etq2. subst tyd.
  assert (Hdf : df = 0) by (apply Nat.eqb_eq; apply Bool.negb_false_iff; exact Edf).
  subst df.
  apply Bool.orb_false_iff in Eptr. destruct Eptr as [Ep Ea].
  split; [ reflexivity | ].
  eapply Stmtbl_SFunCall.
  - apply LookupFun_fn_iff; exact Efd.
  - eapply bindParams_sound; exact Ebp.
  - eapply initDecls_sound; exact Eid.
  - reflexivity.
  - apply LookupL_fn_iff; exact Efl.
  - reflexivity.
  - apply LookupAttrs_fn_iff; exact Eat.
  - apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ep.
  - apply AttrNotIn_fn_iff. apply attrIn_false_notIn. exact Ea.
  - apply LookupTau_fn_iff; exact Etf.
  - eapply eval_lv_sound; exact E0.
  - apply ResolveLoc_fn_iff; exact Er.
  - apply LookupTau_fn_iff; exact Etd.
  - exact Hrun.
  - apply CopyOut_fn_iff; exact Ecp.
  - exact Hm.
  - exact Hu.
  - exact Hf.
  - exact Hl.
Qed.

Lemma step_loopgo_eps : forall f g env mm var z1 z2 z3 body mu0 rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm
    (bl_Runtime (rt_LoopGo var z1 z2 z3 body bl_Eps mu0) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm
    (bl_Runtime (rt_LoopGo var z1 z2 z3 body bl_Eps mu0) rest) env mm' bb' out.
Proof.
  intros f g env mm var z1 z2 z3 body mu0 rest env' mm' bb' out H.
  simpl in H.
  pb H loc0 E0. pb H loc Er.
  destruct loc0 as [b0 d0]. destruct loc as [bid off]. simpl in H.
  pb H m1 Es.
  inversion H; subst. split; [ reflexivity | ].
  eapply Stmtbl_SLoopGoDone.
  - eapply eval_lv_sound; exact E0.
  - apply ResolveLoc_fn_iff; exact Er.
  - apply SetMut_fn_iff; exact Es.
  - reflexivity.
Qed.

Lemma step_loopgo_exit : forall f g env mm var z1 z2 z3 body cr mu0 rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm
    (bl_Runtime (rt_LoopGo var z1 z2 z3 body (bl_Exit cr) mu0) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm
    (bl_Runtime (rt_LoopGo var z1 z2 z3 body (bl_Exit cr) mu0) rest)
    env mm' bb' out.
Proof.
  intros f g env mm var z1 z2 z3 body cr mu0 rest env' mm' bb' out H.
  simpl in H.
  pb H loc0 E0. pb H loc Er.
  destruct loc0 as [b0 d0]. destruct loc as [bid off]. simpl in H.
  pb H m1 Es.
  inversion H; subst. split; [ reflexivity | ].
  eapply Stmtbl_SLoopGoExit.
  - eapply eval_lv_sound; exact E0.
  - apply ResolveLoc_fn_iff; exact Er.
  - apply SetMut_fn_iff; exact Es.
Qed.

Lemma step_loopgo_cycle : forall f g env mm var z1 z2 z3 body cr mu0 rest env' mm' bb' out,
  step_bl (Datatypes.S f) g env mm
    (bl_Runtime (rt_LoopGo var z1 z2 z3 body (bl_Cycle cr) mu0) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm
    (bl_Runtime (rt_LoopGo var z1 z2 z3 body (bl_Cycle cr) mu0) rest)
    env mm' bb' out.
Proof.
  intros f g env mm var z1 z2 z3 body cr mu0 rest env' mm' bb' out H.
  simpl in H.
  pb H loc0 E0. pb H loc Er.
  destruct loc0 as [b0 d0]. destruct loc as [bid off]. simpl in H.
  pb H m1 Es.
  inversion H; subst. split; [ reflexivity | ].
  eapply Stmtbl_SLoopGoCycle.
  - eapply eval_lv_sound; exact E0.
  - apply ResolveLoc_fn_iff; exact Er.
  - apply SetMut_fn_iff; exact Es.
  - reflexivity.
Qed.

Lemma step_loopgo_stmt : forall f g env mm var z1 z2 z3 body s1 cr mu0 rest env' mm' bb' out,
  (forall g env mm bb env' mm' bb' out,
     step_bl f g env mm bb = Ok (env', mm', bb', out) ->
     env' = env /\ Stmtbl g env mm bb env mm' bb' out) ->
  step_bl (Datatypes.S f) g env mm
    (bl_Runtime (rt_LoopGo var z1 z2 z3 body (bl_Stmt s1 cr) mu0) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm
    (bl_Runtime (rt_LoopGo var z1 z2 z3 body (bl_Stmt s1 cr) mu0) rest)
    env mm' bb' out.
Proof.
  intros f g env mm var z1 z2 z3 body s1 cr mu0 rest env' mm' bb' out IHs H.
  simpl in H.
  revert H.
  destruct (step_bl f g env mm (bl_Stmt s1 cr))
    as [[[[env1 m1] cur1] oc] | er out1] eqn:Er;
    intro H; simpl in H; [ | discriminate H ].
  inversion H; subst.
  destruct (IHs _ _ _ _ _ _ _ _ Er) as [E1 Hs].
  split; [ exact E1 | ].
  eapply Stmtbl_SLoopGoStep.
  exact Hs.
Qed.

Lemma step_loopgo_rt : forall f g env mm var z1 z2 z3 body x' z4 z5 z6 bl3 bl4 mu' cr mu0 rest
    env' mm' bb' out,
  (forall g env mm bb env' mm' bb' out,
     step_bl f g env mm bb = Ok (env', mm', bb', out) ->
     env' = env /\ Stmtbl g env mm bb env mm' bb' out) ->
  step_bl (Datatypes.S f) g env mm
    (bl_Runtime (rt_LoopGo var z1 z2 z3 body
       (bl_Runtime (rt_LoopGo x' z4 z5 z6 bl3 bl4 mu') cr) mu0) rest)
    = Ok (env', mm', bb', out) ->
  env' = env /\
  Stmtbl g env mm
    (bl_Runtime (rt_LoopGo var z1 z2 z3 body
       (bl_Runtime (rt_LoopGo x' z4 z5 z6 bl3 bl4 mu') cr) mu0) rest)
    env mm' bb' out.
Proof.
  intros f g env mm var z1 z2 z3 body x' z4 z5 z6 bl3 bl4 mu' cr mu0 rest
    env' mm' bb' out IHs H.
  simpl in H.
  revert H.
  destruct (step_bl f g env mm (bl_Runtime (rt_LoopGo x' z4 z5 z6 bl3 bl4 mu') cr))
    as [[[[env1 m1] cur1] oc] | er out1] eqn:Er;
    intro H; simpl in H; [ | discriminate H ].
  inversion H; subst.
  destruct (IHs _ _ _ _ _ _ _ _ Er) as [E1 Hs].
  split; [ exact E1 | ].
  eapply Stmtbl_SLoopGoStepLoop.
  exact Hs.
Qed.

Lemma step_sound_aux : forall f,
  (forall g env mm bb env' mm' bb' out,
     step_bl f g env mm bb = Ok (env', mm', bb', out) ->
     env' = env /\ Stmtbl g env mm bb env mm' bb' out) ->
  (forall g env mm bb env' mm' out,
     run_bl f g env mm bb = Ok (env', mm', out) ->
     env' = env /\ StmtblStar g env mm bb env mm' out) ->
  forall g env mm bb env' mm' bb' out,
    step_bl (Datatypes.S f) g env mm bb = Ok (env', mm', bb', out) ->
    env' = env /\ Stmtbl g env mm bb env mm' bb' out.
Proof.
  intros f IHs IHr g env mm bb env' mm' bb' out H.
  destruct bb as [s0 rest | rest | rest | | rt rest].
  - destruct s0 as [lv ex | lv fn args | var el | lv1 lv2 | cond th el
                   | var e1 e2 e3 body | var | var bel | var | sub args | lv].
    + destruct lv as [x1 | x1 idxs];
        destruct ex as [v0 | lvx | op e1' | e1' op e2'].
      all: try (destruct lvx as [x2 | x2 idxs2]).
      2: exact (step_assign_special _ _ _ _ _ _ _ _ _ _ _ H).
      all: (eapply step_assign_general;
            [ intros x1' x2' E1' E2'; first [ discriminate E1' | discriminate E2' ]
            | exact H ]).
    + eapply step_funcall_sound; [ exact IHr | exact H ].
    + eapply step_arrassign_sound; exact H.
    + eapply step_ptrassign_sound; exact H.
    + eapply step_if_sound; exact H.
    + eapply step_do_sound; exact H.
    + eapply step_allocscalar_sound; exact H.
    + eapply step_allocarray_sound; exact H.
    + eapply step_dealloc_sound; exact H.
    + eapply step_call_sound; [ exact IHr | exact H ].
    + eapply step_write_sound; exact H.
  - simpl in H. discriminate H.
  - simpl in H. discriminate H.
  - simpl in H. discriminate H.
  - destruct rt as [var z1 z2 z3 body cur mu0].
    destruct cur as [s1 cr | cr | cr | | rt2 cr].
    + eapply step_loopgo_stmt; [ exact IHs | exact H ].
    + eapply step_loopgo_exit; exact H.
    + eapply step_loopgo_cycle; exact H.
    + eapply step_loopgo_eps; exact H.
    + destruct rt2 as [x' z4 z5 z6 bl3 bl4 mu'].
      eapply step_loopgo_rt; [ exact IHs | exact H ].
Qed.

Lemma run_cons_sound : forall f g env mm bb env' mm' out,
  (forall g env mm bb env' mm' bb' out,
     step_bl f g env mm bb = Ok (env', mm', bb', out) ->
     env' = env /\ Stmtbl g env mm bb env mm' bb' out) ->
  (forall g env mm bb env' mm' out,
     run_bl f g env mm bb = Ok (env', mm', out) ->
     env' = env /\ StmtblStar g env mm bb env mm' out) ->
  bb <> bl_Eps ->
  run_bl (Datatypes.S f) g env mm bb = Ok (env', mm', out) ->
  env' = env /\ StmtblStar g env mm bb env mm' out.
Proof.
  intros f g env mm bb env' mm' out IHs IHr Hne H.
  rewrite run_step_eq in H; [ | exact Hne ].
  revert H.
  destruct (step_bl f g env mm bb) as [[[[env1 m1] bb1] o1] | er out1] eqn:Es;
    intro H; [ simpl in H | discriminate H ].
  revert H.
  destruct (run_bl f g env1 m1 bb1) as [[[env2 m2] o2] | er out2] eqn:Er;
    intro H; [ simpl in H | simpl in H; discriminate H ].
  inversion H; subst.
  destruct (IHs _ _ _ _ _ _ _ _ Es) as [E1 Hs].
  subst env1.
  destruct (IHr _ _ _ _ _ _ _ Er) as [E2 Hr].
  split; [ exact E2 | ].
  eapply StmtblS_Step; [ exact Hs | exact Hr | apply OAppend_fn_iff; reflexivity ].
Qed.

Lemma step_run_sound : forall fuel : nat,
  (forall g env mm bb env' mm' bb' out,
     step_bl fuel g env mm bb = Ok (env', mm', bb', out) ->
     env' = env /\ Stmtbl g env mm bb env mm' bb' out) /\
  (forall g env mm bb env' mm' out,
     run_bl fuel g env mm bb = Ok (env', mm', out) ->
     env' = env /\ StmtblStar g env mm bb env mm' out).
Proof.
  induction fuel as [| f IH].
  - split.
    + intros g env mm bb env' mm' bb' out H. simpl in H. discriminate H.
    + intros g env mm bb env' mm' out H. simpl in H. discriminate H.
  - destruct IH as [IHs IHr].
    split.
    + exact (step_sound_aux f IHs IHr).
    + intros g env mm bb env' mm' out H.
      destruct bb as [s0 rest | rest | rest | | rt rest].
      all: try (eapply run_cons_sound;
                [ exact IHs | exact IHr | discriminate | exact H ]).
      simpl in H. inversion H; subst.
      split; [ reflexivity | apply StmtblS_Refl ].
Qed.

Theorem step_bl_sound : forall fuel g env mm bb env' mm' bb' out,
  step_bl fuel g env mm bb = Ok (env', mm', bb', out) ->
  Stmtbl g env mm bb env' mm' bb' out.
Proof.
  intros fuel g env mm bb env' mm' bb' out H.
  destruct (step_run_sound fuel) as [Hs _].
  destruct (Hs _ _ _ _ _ _ _ _ H) as [E Hst].
  subst env'. exact Hst.
Qed.

Theorem run_bl_sound : forall fuel g env mm bb env' mm' out,
  run_bl fuel g env mm bb = Ok (env', mm', out) ->
  env' = env /\ StmtblStar g env mm bb env mm' out.
Proof.
  intros fuel g env mm bb env' mm' out H.
  destruct (step_run_sound fuel) as [_ Hr].
  exact (Hr _ _ _ _ _ _ _ H).
Qed.

Lemma run_prog_core_sound : forall fuel dl bb gp mm out,
  bind (initDecls_fn fuel dl gp L_Empty M_Empty) (fun id0 =>
    match id0 with
    | (env, m1) =>
        bind (run_bl fuel gp env m1 bb) (fun r0 =>
        match r0 with
        | (_, m', oc) => Ok (m', oc)
        end)
    end) = Ok (mm, out) ->
  exists L5 M1,
    InitDecls dl gp L_Empty M_Empty L5 M1 /\
    StmtblStar gp L5 M1 bb L5 mm out.
Proof.
  intros fuel dl bb gp mm out H.
  revert H.
  destruct (initDecls_fn fuel dl gp L_Empty M_Empty)
    as [[env m1] | er out1] eqn:Ei;
    intro H; simpl in H;
    [ | discriminate H ].
  revert H.
  destruct (run_bl fuel gp env m1 bb)
    as [[[env2 m2] oc] | er out1] eqn:Er;
    intro H; simpl in H;
    [ | discriminate H ].
  inversion H; subst.
  destruct (run_bl_sound _ _ _ _ _ _ _ _ Er) as [E Hst].
  subst env2.
  exists env, m1.
  split.
  - eapply initDecls_sound. exact Ei.
  - exact Hst.
Qed.

Theorem run_program_sound : forall fuel pr mm out,
  run_program fuel pr = Ok (mm, out) -> Program pr mm out.
Proof.
  intros fuel pr mm out H.
  destruct pr as [mp].
  destruct mp as [x5 body].
  destruct body as [dl bb | dl bb dfl].
  - destruct (run_prog_core_sound fuel dl bb G_Empty mm out H)
      as [L5 [M1 [Hi Hs]]].
    exact (Prog_Main x5 dl bb mm out L5 M1 Hi Hs).
  - destruct (run_prog_core_sound fuel dl bb (buildProcs_fn dfl) mm out H)
      as [L5 [M1 [Hi Hs]]].
    refine (Prog_MainC x5 dl bb dfl mm out (buildProcs_fn dfl) L5 M1 _ Hi Hs).
    apply BuildProcs_fn_iff.
    reflexivity.
Qed.

(* ===================================================================== *)
(* 4. Completeness: derivation  ->  interpreter Ok                       *)
(* ===================================================================== *)

Scheme EvalLV_mut := Induction for EvalLV Sort Prop
with EvalRV_mut := Induction for EvalRV Sort Prop
with EvalRVS_mut := Induction for EvalRVS Sort Prop.

Combined Scheme Eval_mutind from EvalLV_mut, EvalRV_mut, EvalRVS_mut.

Definition PLV (l : lv) (g : G) (env : L) (mm : M) (loc : ell) : Prop :=
  exists f0, forall f, f0 <= f -> eval_lv f g env mm l = Ok loc.

Definition PRV (ex : e) (g : G) (env : L) (mm : M) (val : v) : Prop :=
  exists f0, forall f, f0 <= f -> eval_rv f g env mm ex = Ok val.

Definition PRVS (el : elist) (g : G) (env : L) (mm : M) (vl : vlist) : Prop :=
  exists f0, forall f, f0 <= f -> eval_rvs f g env mm el = Ok vl.

Lemma max_le_both : forall a b0 c, Nat.max a b0 <= c -> a <= c /\ b0 <= c.
Proof.
  intros a b0 c H. split.
  - exact (Nat.le_trans _ _ _ (Nat.le_max_l a b0) H).
  - exact (Nat.le_trans _ _ _ (Nat.le_max_r a b0) H).
Qed.

Lemma eval_complete_aux :
  (forall l g env mm loc, EvalLV l g env mm loc -> PLV l g env mm loc) /\
  (forall ex g env mm val, EvalRV ex g env mm val -> PRV ex g env mm val) /\
  (forall el g env mm vl, EvalRVS el g env mm vl -> PRVS el g env mm vl).
Proof.
  apply (Eval_mutind
           (fun l g env mm loc _ => PLV l g env mm loc)
           (fun ex g env mm val _ => PRV ex g env mm val)
           (fun el g env mm vl _ => PRVS el g env mm vl)).
  all: try cbv beta.
  - intros x5 G5 L5 M5 ell5 Hl.
    unfold PLV.
    exists 1.
    intros f Hf.
    destruct f as [| f']; [ inversion Hf | ].
    rewrite eval_lv_var.
    apply LookupL_fn_iff in Hl.
    rewrite Hl; try reflexivity.
  - intros x5 el G5 L5 M5 b2 d2 ell5 b1 d1 n5 mt vl
           Hlv IHlv Hres Hrk Hge Hm Hrvs IHrvs Hal.
    unfold PLV.
    destruct IHlv as [f1 Hf1].
    destruct IHrvs as [f2 Hf2].
    exists (Datatypes.S (Nat.max f1 f2)).
    intros f Hf.
    destruct f as [| f']; [ inversion Hf | ].
    apply le_S_n in Hf.
    destruct (max_le_both _ _ _ Hf) as [H1 H2].
    apply ResolveLoc_fn_iff in Hres.
    apply LookupRank_fn_iff in Hrk.
    apply LookupMeta_fn_iff in Hm.
    apply arrayLoc_spec in Hal.
    destruct (ge1_facts n5 Hge) as [_ [_ Hlt]].
    rewrite eval_lv_arr.
    rewrite (Hf1 f' H1).
    simpl.
    rewrite Hres.
    simpl.
    rewrite Hrk.
    simpl.
    rewrite Hlt.
    simpl.
    rewrite Hm.
    simpl.
    rewrite (Hf2 f' H2).
    simpl.
    rewrite Hal; simpl; try reflexivity.
  - intros v5 G5 L5 M5.
    unfold PRV.
    exists 1.
    intros f Hf.
    destruct f as [| f']; [ inversion Hf | ].
    exact (eval_rv_val f' G5 L5 M5 v5).
  - intros x5 G5 L5 M5 v5 b5 d5 b1 d1 n5 Hlv IHlv Hres Hrk Hz Hld.
    unfold PRV.
    destruct IHlv as [f1 Hf1].
    exists (Datatypes.S f1).
    intros f Hf.
    destruct f as [| f']; [ inversion Hf | ].
    apply le_S_n in Hf.
    apply ResolveLoc_fn_iff in Hres.
    apply LookupRank_fn_iff in Hrk.
    apply Load_fn_iff in Hld.
    subst n5.
    rewrite eval_rv_var.
    rewrite (Hf1 f' Hf).
    simpl.
    rewrite Hres.
    simpl.
    rewrite Hrk.
    simpl.
    exact Hld.
  - intros uo e1 G5 L5 M5 v' w1 Hrv IHrv Hop.
    unfold PRV.
    destruct IHrv as [f1 Hf1].
    exists (Datatypes.S f1).
    intros f Hf.
    destruct f as [| f']; [ inversion Hf | ].
    apply le_S_n in Hf.
    rewrite eval_rv_un.
    rewrite (Hf1 f' Hf).
    simpl.
    exact (proj1 (evalUnOp_spec _ _ _) Hop).
  - intros e1 bo e2 G5 L5 M5 v' w1 w2 Hr1 IH1 Hr2 IH2 Hop.
    unfold PRV.
    destruct IH1 as [f1 Hfa].
    destruct IH2 as [f2 Hfb].
    exists (Datatypes.S (Nat.max f1 f2)).
    intros f Hf.
    destruct f as [| f']; [ inversion Hf | ].
    apply le_S_n in Hf.
    destruct (max_le_both _ _ _ Hf) as [H1 H2].
    rewrite eval_rv_bin.
    rewrite (Hfa f' H1).
    simpl.
    rewrite (Hfb f' H2).
    simpl.
    exact (proj1 (evalBinOp_spec _ _ _ _) Hop).
  - intros x5 el G5 L5 M5 v' loc Hlv IHlv Hld.
    unfold PRV.
    destruct IHlv as [f1 Hf1].
    exists (Datatypes.S f1).
    intros f Hf.
    destruct f as [| f']; [ inversion Hf | ].
    apply le_S_n in Hf.
    rewrite eval_rv_arr.
    rewrite (Hf1 f' Hf).
    simpl.
    exact (proj1 (Load_fn_iff _ _ _) Hld).
  - intros G5 L5 M5.
    unfold PRVS.
    exists 1.
    intros f Hf.
    destruct f as [| f']; [ inversion Hf | ].
    exact (eval_rvs_nil f' G5 L5 M5).
  - intros e1 el G5 L5 M5 w1 vl Hr IHr Hs IHs.
    unfold PRVS.
    destruct IHr as [f1 Hfr].
    destruct IHs as [f2 Hfs].
    exists (Datatypes.S (Nat.max f1 f2)).
    intros f Hf.
    destruct f as [| f']; [ inversion Hf | ].
    apply le_S_n in Hf.
    destruct (max_le_both _ _ _ Hf) as [H1 H2].
    rewrite eval_rvs_cons.
    rewrite (Hfr f' H1).
    simpl.
    rewrite (Hfs f' H2); simpl; try reflexivity.
Qed.

Theorem eval_lv_complete : forall l g env mm loc,
  EvalLV l g env mm loc -> exists fuel, eval_lv fuel g env mm l = Ok loc.
Proof.
  intros l g env mm loc H.
  destruct eval_complete_aux as [Hlv _].
  destruct (Hlv l g env mm loc H) as [f0 Hf].
  exists f0.
  apply Hf.
  apply Nat.le_refl.
Qed.

Theorem eval_rv_complete : forall ex g env mm val,
  EvalRV ex g env mm val -> exists fuel, eval_rv fuel g env mm ex = Ok val.
Proof.
  intros ex g env mm val H.
  destruct eval_complete_aux as [_ [Hrv _]].
  destruct (Hrv ex g env mm val H) as [f0 Hf].
  exists f0.
  apply Hf.
  apply Nat.le_refl.
Qed.

Theorem eval_rvs_complete : forall el g env mm vl,
  EvalRVS el g env mm vl -> exists fuel, eval_rvs fuel g env mm el = Ok vl.
Proof.
  intros el g env mm vl H.
  destruct eval_complete_aux as [_ [_ Hrvs]].
  destruct (Hrvs el g env mm vl H) as [f0 Hf].
  exists f0.
  apply Hf.
  apply Nat.le_refl.
Qed.

Theorem evalBounds_complete : forall bel g env mm bnds,
  EvalBounds bel g env mm bnds ->
  exists fuel, evalBounds_fn fuel bel g env mm = Ok bnds.
Proof.
  intros bel g env mm bnds H.
  induction H as [G5 L5 M5 | e1 e2 bl5 G5 L5 M5 z1 z2 bpl5 H1 H2 H3 IH].
  - exists 1.
    simpl.
    reflexivity.
  - destruct (eval_rv_complete _ _ _ _ _ H1) as [f1 E1].
    destruct (eval_rv_complete _ _ _ _ _ H2) as [f2 E2].
    destruct IH as [f3 E3].
    exists (Datatypes.S (Nat.max f1 (Nat.max f2 f3))).
    assert (L1 : f1 <= Nat.max f1 (Nat.max f2 f3)) by apply Nat.le_max_l.
    assert (L2 : f2 <= Nat.max f1 (Nat.max f2 f3)).
    { exact (Nat.le_trans _ _ _ (Nat.le_max_l f2 f3) (Nat.le_max_r f1 _)). }
    assert (L3 : f3 <= Nat.max f1 (Nat.max f2 f3)).
    { exact (Nat.le_trans _ _ _ (Nat.le_max_r f2 f3) (Nat.le_max_r f1 _)). }
    pose proof (eval_rv_mono _ _ _ _ _ _ _ L1 E1) as E1'.
    pose proof (eval_rv_mono _ _ _ _ _ _ _ L2 E2) as E2'.
    pose proof (evalBounds_mono _ _ _ _ _ _ _ L3 E3) as E3'.
    simpl.
    rewrite E1'.
    simpl.
    rewrite E2'.
    simpl.
    rewrite E3'.
    simpl.
    reflexivity.
Qed.

Lemma ea_tail_copy_default : forall f p ex g env mm rest v1,
  copyIn_fn p = true -> NotName ex -> eval_rv f g env mm ex = Ok v1 ->
  ea_tail f p ex g env mm rest = Ok (actlist_Cons (act_Copy v1) rest).
Proof.
  intros f p ex g env mm rest v1 Hc Hn Hv.
  revert Hv.
  unfold ea_tail.
  rewrite Hc.
  destruct Hn as [v0 | op e1 | e1 op e2 | x5 el5];
    intro Hv;
    cbv beta iota zeta;
    match goal with
    | |- context [notName_fn ?x] =>
        let Hnn := fresh "Hnn" in
        assert (Hnn : notName_fn x = true) by reflexivity;
        rewrite Hnn
    end;
    simpl;
    rewrite Hv;
    try reflexivity.
Qed.

Lemma ea_tail_copy_name : forall f p x5 g env mm rest v1 loc,
  copyIn_fn p = true -> lookupL_fn env x5 = Some loc ->
  matchRank_fn osh_None mm loc (expr_LVal (lv_Var x5)) = true ->
  eval_rv f g env mm (expr_LVal (lv_Var x5)) = Ok v1 ->
  ea_tail f p (expr_LVal (lv_Var x5)) g env mm rest
    = Ok (actlist_Cons (act_Copy v1) rest).
Proof.
  intros f p x5 g env mm rest v1 loc Hc Hl Hm Hv.
  unfold ea_tail.
  rewrite Hc.
  cbv beta iota zeta.
  rewrite Hl.
  simpl.
  rewrite Hm.
  simpl.
  rewrite Hv.
  try reflexivity.
Qed.

Lemma ea_tail_alias : forall f md ty ats sh y lvx g env mm rest loc0 loc,
  copyIn_fn (param_Param md ty ats sh y) = false ->
  eval_lv f g env mm lvx = Ok loc0 ->
  matchRank_fn sh mm loc0 (expr_LVal lvx) = true ->
  dummyAttrsOK_fn (param_Param md ty ats sh y) mm loc0 = true ->
  assocLoc_fn (param_Param md ty ats sh y) mm loc0 = Ok loc ->
  ea_tail f (param_Param md ty ats sh y) (expr_LVal lvx) g env mm rest
    = Ok (actlist_Cons (act_Alias loc0 loc) rest).
Proof.
  intros f md ty ats sh y lvx g env mm rest loc0 loc Hc He Hm Hd Ha.
  unfold ea_tail.
  rewrite Hc.
  cbv beta iota zeta.
  rewrite He.
  simpl.
  rewrite Hm.
  simpl.
  rewrite Hd.
  simpl.
  rewrite Ha.
  try reflexivity.
Qed.

Theorem evalActuals_complete : forall pl el g env mm al,
  EvalActuals pl el g env mm al ->
  exists fuel, evalActuals_fn fuel pl el g env mm = Ok al.
Proof.
  intros pl el g env mm al H.
  induction H as
    [ G5 L5 M5
    | p5 prest x5 erest G5 L5 M5 v5 rest ell5 Hc Hl Hm Hv Hrec IH
    | p5 prest e5 erest G5 L5 M5 v5 rest Hc Hn Hv Hrec IH
    | m5 ty5 ats5 sh5 y5 prest lv5 erest G5 L5 M5 loc0 loc rest
        Hnc He Hm Hd Ha Hrec IH ].
  - exists 1. reflexivity.
  - destruct IH as [f1 E1].
    destruct (eval_rv_complete _ _ _ _ _ Hv) as [f2 E2].
    exists (Datatypes.S (Nat.max f1 f2)).
    assert (L1 : f1 <= Nat.max f1 f2) by apply Nat.le_max_l.
    assert (L2 : f2 <= Nat.max f1 f2) by apply Nat.le_max_r.
    pose proof (evalActuals_mono _ _ _ _ _ _ _ _ L1 E1) as E1'.
    pose proof (eval_rv_mono _ _ _ _ _ _ _ L2 E2) as E2'.
    rewrite evalActuals_cons_eq.
    rewrite E1'.
    exact (ea_tail_copy_name _ _ _ _ _ _ _ _ _
             (proj1 (CopyInP_fn_iff _) Hc)
             (proj1 (LookupL_fn_iff _ _ _) Hl)
             (proj1 (MatchRank_fn_iff _ _ _ _) Hm)
             E2').
  - destruct IH as [f1 E1].
    destruct (eval_rv_complete _ _ _ _ _ Hv) as [f2 E2].
    exists (Datatypes.S (Nat.max f1 f2)).
    assert (L1 : f1 <= Nat.max f1 f2) by apply Nat.le_max_l.
    assert (L2 : f2 <= Nat.max f1 f2) by apply Nat.le_max_r.
    pose proof (evalActuals_mono _ _ _ _ _ _ _ _ L1 E1) as E1'.
    pose proof (eval_rv_mono _ _ _ _ _ _ _ L2 E2) as E2'.
    rewrite evalActuals_cons_eq.
    rewrite E1'.
    exact (ea_tail_copy_default _ _ _ _ _ _ _ _
             (proj1 (CopyInP_fn_iff _) Hc) Hn E2').
  - destruct IH as [f1 E1].
    destruct (eval_lv_complete _ _ _ _ _ He) as [f2 E2].
    exists (Datatypes.S (Nat.max f1 f2)).
    assert (L1 : f1 <= Nat.max f1 f2) by apply Nat.le_max_l.
    assert (L2 : f2 <= Nat.max f1 f2) by apply Nat.le_max_r.
    pose proof (evalActuals_mono _ _ _ _ _ _ _ _ L1 E1) as E1'.
    pose proof (eval_lv_mono _ _ _ _ _ _ _ L2 E2) as E2'.
    rewrite evalActuals_cons_eq.
    rewrite E1'.
    exact (ea_tail_alias _ _ _ _ _ _ _ _ _ _ _ _ _
             (proj1 (NotCopyInP_fn_iff _) Hnc)
             E2'
             (proj1 (MatchRank_fn_iff _ _ _ _) Hm)
             (proj1 (DummyAttrs_fn_iff _ _ _) Hd)
             (proj1 (AssocLoc_fn_iff _ _ _ _) Ha)).
Qed.

(* bindRest_fn is structurally recursive: no fuel *)
Theorem bindRest_complete : forall pl al sm mm l1 l2 sm' mm',
  BindRest pl al sm mm l1 l2 sm' mm' ->
  bindRest_fn pl al sm mm = Ok (l1, l2, sm', mm').
Proof.
  intros pl al sm mm l1 l2 sm' mm' H.
  induction H as
    [ S5 M5
    | ty ats osh x5 prest ell5 b5 d5 arest S_5 M_5 L1 L2 S' M' S1 M1
        Hp Hlk Hrec IH
    | ty ats osh x5 prest ell5 b5 d5 arest S_5 M_5 L1 L2 S' M' b' d' S1 M1 S2 M2
        Ha Hnp Hld Hd' Hl1 Hl2 Hrec IH
    | ty ats osh x5 prest ell5 b5 d5 arest S_5 M_5 L1 L2 S' M' S1 M1
        Ha Hnp Hld Hl1 Hrec IH
    | ty ats nn x5 prest ell5 b5 d5 arest S_5 M_5 L1 L2 S' M' S1 M1
        Hnp Hna Hl1 Hrec IH
    | ty ats x5 prest val arest S5 M_5 L1 b5 d5 L2 S' M' M1 M2 M3
        Hal Hd Hs Hl Hrec IH
    | ty ats osh x5 prest ell5 ell' arest S5 M5 L1 L2 S' M' Hnp Hna Hrec IH
    | ty ats osh x5 prest ell5 ell' arest S5 M5 L1 L2 S' M' Hp Hrec IH
    | ty ats osh x5 prest ell5 ell' arest S5 M5 L1 L2 S' M' Ha Hrec IH
    | ty ats x5 prest ell5 ell' arest S5 M_5 L1 L2 S' M' M1 Hnp Hna Hs Hrec IH
    | ty ats nn x5 prest ell5 b5 d' arest S5 M_5 L1 L2 S' M'
        n_5 kd ats' bnds ty' mu n1 vl d5 M1
        Hnp Hna Hr Hge Hm Hs Hu Hd Has Hrec IH
    | ty ats osh x5 prest ell5 ell' arest S5 M_5 L1 L2 S' M' M1 Hp Hs Hrec IH
    | ty ats osh x5 prest ell5 b5 d5 arest S5 M_5 L1 L2 S' M' b' d' M1 M2
        Ha Hnp Hld Hd' Hdl Hs Hrec IH
    | ty ats osh x5 prest ell5 b5 d5 arest S5 M5 L1 L2 S' M'
        Ha Hnp Hld Hrec IH ].
  - reflexivity.
  - destruct osh as [bel | nn | ];
      apply LockIn_fn_iff in Hlk;
      apply AttrIn_fn_iff in Hp;
      simpl; rewrite Hp; simpl; rewrite Hlk; simpl; rewrite IH;
      try reflexivity.
  - destruct osh as [bel | nn | ];
      apply AttrIn_fn_iff in Ha;
      apply AttrNotIn_fn_iff in Hnp;
      apply attrNotIn_true_in_false in Hnp;
      apply Load_fn_iff in Hld;
      apply LockIn_fn_iff in Hl1;
      apply LockIn_fn_iff in Hl2;
      subst d';
      simpl; rewrite Hnp; simpl; rewrite Ha; simpl; rewrite Hld; simpl;
      rewrite Hl1; simpl; rewrite Hl2; simpl; rewrite IH;
      try reflexivity.
  - destruct osh as [bel | nn | ];
      apply AttrIn_fn_iff in Ha;
      apply AttrNotIn_fn_iff in Hnp;
      apply attrNotIn_true_in_false in Hnp;
      apply Load_fn_iff in Hld;
      apply LockIn_fn_iff in Hl1;
      simpl; rewrite Hnp; simpl; rewrite Ha; simpl; rewrite Hld; simpl;
      rewrite Hl1; simpl; rewrite IH;
      try reflexivity.
  - apply AttrNotIn_fn_iff in Hnp.
    apply AttrNotIn_fn_iff in Hna.
    apply attrNotIn_true_in_false in Hnp.
    apply attrNotIn_true_in_false in Hna.
    apply LockIn_fn_iff in Hl1.
    simpl.
    rewrite Hnp.
    simpl.
    rewrite Hna.
    simpl.
    rewrite Hl1.
    simpl.
    rewrite IH.
    try reflexivity.
    - apply AllocScalar_fn_iff in Hal.
    destruct (allocScalar_inv _ _ _ _ _ _ _ Hal) as [E1 E2].
    subst M1 b5.
    apply Store_fn_iff in Hs.
    apply Lock_fn_iff in Hl.
    subst d5.
    simpl.
    rewrite Hs.
    simpl.
    rewrite Hl.
    simpl.
    rewrite IH.
    simpl.
    try reflexivity.
  - destruct osh as [bel | nn | ]; simpl; rewrite IH; try reflexivity.
  - destruct osh as [bel | nn | ]; simpl; rewrite IH; try reflexivity.
  - destruct osh as [bel | nn | ]; simpl; rewrite IH; try reflexivity.
  - destruct ell' as [bid off].
    apply AttrNotIn_fn_iff in Hnp.
    apply AttrNotIn_fn_iff in Hna.
    apply attrNotIn_true_in_false in Hnp.
    apply attrNotIn_true_in_false in Hna.
    apply Store_fn_iff in Hs.
    simpl.
    rewrite Hnp.
    simpl.
    rewrite Hna.
    simpl.
    rewrite Hs.
    simpl.
    rewrite IH.
    try reflexivity.
  - apply AttrNotIn_fn_iff in Hnp.
    apply AttrNotIn_fn_iff in Hna.
    apply attrNotIn_true_in_false in Hnp.
    apply attrNotIn_true_in_false in Hna.
    apply LookupRank_fn_iff in Hr.
    apply LookupMeta_fn_iff in Hm.
    rewrite bplSize_spec in Hs.
    apply UndefVals_fn_iff in Hu.
    subst d5.
    apply Arraystore_fn_iff in Has.
    destruct (ge1_facts _ Hge) as [_ [_ Hlt]].
    simpl.
    rewrite Hnp.
    simpl.
    rewrite Hna.
    simpl.
    rewrite Hr.
    simpl.
    rewrite Hlt.
    simpl.
    rewrite Hm.
    simpl.
    rewrite Hs.
    rewrite Hu.
    rewrite Has.
    simpl.
    rewrite IH.
    try reflexivity.
  - destruct ell' as [bid off].
    destruct osh as [bel | nn | ];
      apply AttrIn_fn_iff in Hp;
      apply Store_fn_iff in Hs;
      simpl; rewrite Hp; simpl; rewrite Hs; simpl; rewrite IH;
      try reflexivity.
  - destruct osh as [bel | nn | ];
      apply AttrIn_fn_iff in Ha;
      apply AttrNotIn_fn_iff in Hnp;
      apply attrNotIn_true_in_false in Hnp;
      apply Load_fn_iff in Hld;
      apply Dealloc_fn_iff in Hdl;
      apply Store_fn_iff in Hs;
      subst d';
      simpl; rewrite Hnp; simpl; rewrite Ha; simpl; rewrite Hld; simpl;
      rewrite Hdl; simpl; rewrite Hs; simpl; rewrite IH;
      try reflexivity.
  - destruct osh as [bel | nn | ];
      apply AttrIn_fn_iff in Ha;
      apply AttrNotIn_fn_iff in Hnp;
      apply attrNotIn_true_in_false in Hnp;
      apply Load_fn_iff in Hld;
      simpl; rewrite Hnp; simpl; rewrite Ha; simpl; rewrite Hld; simpl;
      rewrite IH;
      try reflexivity.
Qed.

Theorem bindParams_complete : forall g env mm pl el l1 l2 sm mm',
  BindParams g env mm pl el l1 l2 sm mm' ->
  exists fuel, bindParams_fn fuel g env mm pl el = Ok (l1, l2, sm, mm').
Proof.
  intros g env mm pl el l1 l2 sm mm' H.
  destruct H as [G5 L_5 M5 pl5 el5 L1 L2 S5 M' al oel Hea Hao Hdj Hbr].
  destruct (evalActuals_complete _ _ _ _ _ _ Hea) as [f E].
  exists f.
  apply ActsToOells_fn_iff in Hao.
  apply DisjointArgs_fn_iff in Hdj.
  apply bindRest_complete in Hbr.
  unfold bindParams_fn.
  cbv zeta.
  rewrite E.
  simpl.
  rewrite Hao.
  rewrite Hdj.
  simpl.
  exact Hbr.
Qed.

Lemma bind_Ok_r : forall (A B : Type) (a : A) (k : A -> res B),
  bind (Ok a) k = k a.
Proof. reflexivity. Qed.

Lemma negb_true_false : forall b0 : bool, b0 = true -> negb b0 = false.
Proof. intros [|] H; [ reflexivity | discriminate H ]. Qed.

Lemma allocScalar_eq_inv : forall mm kd ats ty mu m1 bid,
  allocScalar_fn mm kd ats ty mu = (m1, bid) ->
  m1 = M_Bind mm (freshBlock mm)
         (cell_Cell (meta_Meta kd ats bpl_Nil ty 0 mut_True)
                    (mem_Bind mem_Empty 0 v_VUndef))
  /\ bid = freshBlock mm.
Proof.
  intros mm kd ats ty mu m1 bid H.
  rewrite allocScalar_fn_eq in H.
  injection H as H1 H2.
  split; [ symmetry; exact H1 | symmetry; exact H2 ].
Qed.

Lemma alloc_eq_inv : forall mm kd bnds base m1 bid,
  alloc_fn mm kd bnds base = (m1, bid) ->
  m1 = M_Bind mm (freshBlock mm)
         (cell_Cell (meta_Meta kd attrset_Nil bnds (tau_Arr base)
                       (bplRank_fn bnds) mut_True)
                    (undefMem (bplSize_fn bnds)))
  /\ bid = freshBlock mm.
Proof.
  intros mm kd bnds base m1 bid H.
  rewrite alloc_fn_eq in H.
  injection H as H1 H2.
  split; [ symmetry; exact H1 | symmetry; exact H2 ].
Qed.

Lemma init_scalar_ok : forall f ty ats var rest g env mm env' mm',
  notInDomL_fn env var = true ->
  attrIn_fn attr_Pointer ats = false ->
  attrIn_fn attr_Allocatable ats = false ->
  attrIn_fn attr_Parameter ats = false ->
  initDecls_fn f rest g (L_Bind env var (ell_Loc (freshBlock mm) 0))
    (M_Bind mm (freshBlock mm)
       (cell_Cell (meta_Meta kind_Static ats bpl_Nil ty 0 mut_True)
                  (mem_Bind mem_Empty 0 v_VUndef))) = Ok (env', mm') ->
  initDecls_fn (Datatypes.S f)
    (decllist_Cons (decl_Var ty ats osh_None var) rest) g env mm
  = Ok (env', mm').
Proof.
  intros f ty ats var rest g env mm env' mm' Hn Hp Ha Hpar Hr.
  rewrite init_var_none_eq.
  rewrite (negb_true_false _ Hn).
  rewrite allocScalar_fn_eq.
  rewrite Hp, Ha, Hpar.
  try cbv iota beta zeta.
  exact Hr.
Qed.

Lemma init_none_ptr_ok : forall f ty ats var rest g env mm env' mm' m2,
  notInDomL_fn env var = true ->
  (attrIn_fn attr_Pointer ats = true \/ attrIn_fn attr_Allocatable ats = true) ->
  store_fn
    (M_Bind mm (freshBlock mm)
       (cell_Cell (meta_Meta kind_Static ats bpl_Nil ty 0 mut_True)
                  (mem_Bind mem_Empty 0 v_VUndef)))
    (ell_Loc (freshBlock mm) 0) v_VNull = Ok m2 ->
  initDecls_fn f rest g (L_Bind env var (ell_Loc (freshBlock mm) 0)) m2
    = Ok (env', mm') ->
  initDecls_fn (Datatypes.S f)
    (decllist_Cons (decl_Var ty ats osh_None var) rest) g env mm
  = Ok (env', mm').
Proof.
  intros f ty ats var rest g env mm env' mm' m2 Hn Hor Hs Hr.
  rewrite init_var_none_eq.
  rewrite (negb_true_false _ Hn).
  rewrite allocScalar_fn_eq.
  destruct (attrIn_fn attr_Pointer ats) eqn:Ep.
  - try cbv iota beta zeta.
    rewrite Hs.
    exact Hr.
  - destruct Hor as [Hor | Hor].
    + try rewrite Ep in Hor.
      discriminate Hor.
    + rewrite Hor.
      try cbv iota beta zeta.
      rewrite Hs.
      exact Hr.
Qed.

Lemma init_def_ok : forall f ty ats rk var rest g env mm env' mm' m2 m3,
  notInDomL_fn env var = true ->
  (attrIn_fn attr_Pointer ats = true \/ attrIn_fn attr_Allocatable ats = true) ->
  store_fn
    (M_Bind mm (freshBlock mm)
       (cell_Cell (meta_Meta kind_Static ats bpl_Nil ty 0 mut_True)
                  (mem_Bind mem_Empty 0 v_VUndef)))
    (ell_Loc (freshBlock mm) 0) v_VNull = Ok m2 ->
  setRank_fn m2 (freshBlock mm) rk = Ok m3 ->
  initDecls_fn f rest g (L_Bind env var (ell_Loc (freshBlock mm) 0)) m3
    = Ok (env', mm') ->
  initDecls_fn (Datatypes.S f)
    (decllist_Cons (decl_Var ty ats (osh_Deferred rk) var) rest) g env mm
  = Ok (env', mm').
Proof.
  intros f ty ats rk var rest g env mm env' mm' m2 m3 Hn Hor Hs Hsr Hr.
  rewrite init_var_def_eq.
  rewrite (negb_true_false _ Hn).
  rewrite (proj2 (Bool.orb_true_iff _ _) Hor).
  rewrite allocScalar_fn_eq.
  try cbv iota beta zeta.
  rewrite Hs.
  rewrite bind_Ok_r.
  try cbv beta.
  rewrite Hsr.
  exact Hr.
Qed.

Lemma init_arr_ok : forall f base ats bel var rest g env mm env' mm' bnds m2,
  notInDomL_fn env var = true ->
  attrIn_fn attr_Pointer ats = false ->
  attrIn_fn attr_Allocatable ats = false ->
  evalBounds_fn f bel g env mm = Ok bnds ->
  setAttrs_fn
    (M_Bind mm (freshBlock mm)
       (cell_Cell (meta_Meta kind_Static attrset_Nil bnds (tau_Arr base)
                     (bplRank_fn bnds) mut_True)
                  (undefMem (bplSize_fn bnds))))
    (freshBlock mm) ats = Ok m2 ->
  initDecls_fn f rest g (L_Bind env var (ell_Loc (freshBlock mm) 0)) m2
    = Ok (env', mm') ->
  initDecls_fn (Datatypes.S f)
    (decllist_Cons (decl_Var (tau_Arr base) ats (osh_Explicit bel) var) rest)
    g env mm
  = Ok (env', mm').
Proof.
  intros f base ats bel var rest g env mm env' mm' bnds m2 Hn Hp Ha Hb Hsa Hr.
  rewrite init_var_arr_eq.
  rewrite (negb_true_false _ Hn).
  assert (Ho : orb (attrIn_fn attr_Pointer ats)
                   (attrIn_fn attr_Allocatable ats) = false)
    by (rewrite Hp, Ha; try reflexivity).
  rewrite Ho.
  try cbv iota beta zeta.
  rewrite Hb.
  rewrite bind_Ok_r.
  try cbv beta.
  rewrite alloc_fn_eq.
  try cbv iota beta zeta.
  rewrite Hsa.
  exact Hr.
Qed.

Lemma init_withparam_ok : forall f ty ats var ex rest g env mm env' mm' val m2 m3,
  notInDomL_fn env var = true ->
  attrIn_fn attr_Parameter ats = false ->
  eval_rv f g env
    (M_Bind mm (freshBlock mm)
       (cell_Cell (meta_Meta kind_Static attrset_Nil bpl_Nil ty 0 mut_True)
                  (mem_Bind mem_Empty 0 v_VUndef))) ex = Ok val ->
  store_fn
    (M_Bind mm (freshBlock mm)
       (cell_Cell (meta_Meta kind_Static attrset_Nil bpl_Nil ty 0 mut_True)
                  (mem_Bind mem_Empty 0 v_VUndef)))
    (ell_Loc (freshBlock mm) 0) val = Ok m2 ->
  setAttrs_fn m2 (freshBlock mm) ats = Ok m3 ->
  initDecls_fn f rest g (L_Bind env var (ell_Loc (freshBlock mm) 0)) m3
    = Ok (env', mm') ->
  initDecls_fn (Datatypes.S f)
    (decllist_Cons (decl_WithParam ty ats osh_None var ex) rest) g env mm
  = Ok (env', mm').
Proof.
  intros f ty ats var ex rest g env mm env' mm' val m2 m3 Hn Hpar Hev Hs Hsa Hr.
  rewrite init_withparam_eq.
  rewrite (negb_true_false _ Hn).
  rewrite allocScalar_fn_eq.
  try cbv iota beta zeta.
  rewrite Hev.
  rewrite bind_Ok_r.
  try cbv beta.
  rewrite Hs.
  rewrite bind_Ok_r.
  try cbv beta.
  rewrite Hsa.
  rewrite bind_Ok_r.
  try cbv beta.
  rewrite Hpar.
  try cbv iota beta zeta.
  exact Hr.
Qed.

Lemma init_withparam_param_ok :
  forall f ty ats var ex rest g env mm env' mm' val m2 m3 m4,
  notInDomL_fn env var = true ->
  attrIn_fn attr_Parameter ats = true ->
  eval_rv f g env
    (M_Bind mm (freshBlock mm)
       (cell_Cell (meta_Meta kind_Static attrset_Nil bpl_Nil ty 0 mut_True)
                  (mem_Bind mem_Empty 0 v_VUndef))) ex = Ok val ->
  store_fn
    (M_Bind mm (freshBlock mm)
       (cell_Cell (meta_Meta kind_Static attrset_Nil bpl_Nil ty 0 mut_True)
                  (mem_Bind mem_Empty 0 v_VUndef)))
    (ell_Loc (freshBlock mm) 0) val = Ok m2 ->
  setAttrs_fn m2 (freshBlock mm) ats = Ok m3 ->
  lock_fn m3 (freshBlock mm) = Ok m4 ->
  initDecls_fn f rest g (L_Bind env var (ell_Loc (freshBlock mm) 0)) m4
    = Ok (env', mm') ->
  initDecls_fn (Datatypes.S f)
    (decllist_Cons (decl_WithParam ty ats osh_None var ex) rest) g env mm
  = Ok (env', mm').
Proof.
  intros f ty ats var ex rest g env mm env' mm' val m2 m3 m4
         Hn Hpar Hev Hs Hsa Hl Hr.
  rewrite init_withparam_eq.
  rewrite (negb_true_false _ Hn).
  rewrite allocScalar_fn_eq.
  try cbv iota beta zeta.
  rewrite Hev.
  rewrite bind_Ok_r.
  try cbv beta.
  rewrite Hs.
  rewrite bind_Ok_r.
  try cbv beta.
  rewrite Hsa.
  rewrite bind_Ok_r.
  try cbv beta.
  rewrite Hpar.
  try cbv iota beta zeta.
  rewrite Hl.
  exact Hr.
Qed.

Theorem initDecls_complete : forall dl g env mm env' mm',
  InitDecls dl g env mm env' mm' ->
  exists fuel, initDecls_fn fuel dl g env mm = Ok (env', mm').
Proof.
  intros dl g env mm env' mm' H.
  induction H as
    [ G5 L5 M5
    | ty ats x5 rest G5 L5 M_5 L' M' M1 b5 d5 Hn Hp Ha Hpar Hal Hd Hrec IH
    | ty ats x5 rest G5 L5 M_5 L' M' M1 b5 d5 M2 Hn Hp Hal Hd Hs Hrec IH
    | ty ats n5 x5 rest G5 L5 M_5 L' M' M1 b5 d5 M2 kd bnds n1 mu mem5 M3
        Hn Hp Hal Hd Hs Hlk Hcu Hrec IH
    | ty ats x5 rest G5 L5 M_5 L' M' M1 b5 d5 M2 Hn Ha Hal Hd Hs Hrec IH
    | ty ats n5 x5 rest G5 L5 M_5 L' M' M1 b5 d5 M2 kd bnds n1 mu mem5 M3
        Hn Ha Hal Hd Hs Hlk Hcu Hrec IH
    | B5 ats bel x5 rest G5 L5 M_5 L' M' bnds M1 b5 M2 d5
        Hn Hp Ha Heb Hal Hsa Hd Hrec IH
    | ty ats x5 ex rest G5 L5 M_5 L' M' M1 b5 d5 val M2 M3
        Hn Hpar Hal Hd Hev Hs Hsa Hrec IH
    | ty ats x5 ex rest G5 L5 M_5 L' M' M1 b5 d5 val M2 M3 M4
        Hn Hpar Hal Hd Hev Hs Hsa Hl Hrec IH ].
  - exists 1.
    reflexivity.
  - destruct IH as [f1 E1].
    apply AllocScalar_fn_iff in Hal.
    destruct (allocScalar_eq_inv _ _ _ _ _ _ _ Hal) as [Ea Eb].
    subst M1 b5 d5.
    exists (Datatypes.S f1).
    exact (init_scalar_ok f1 ty ats x5 rest G5 L5 M_5 L' M'
             (proj1 (NotInDomL_fn_iff _ _) Hn)
             (attrNotIn_true_in_false _ _ (proj1 (AttrNotIn_fn_iff _ _) Hp))
             (attrNotIn_true_in_false _ _ (proj1 (AttrNotIn_fn_iff _ _) Ha))
             (attrNotIn_true_in_false _ _ (proj1 (AttrNotIn_fn_iff _ _) Hpar))
             E1).
  - destruct IH as [f1 E1].
    apply AllocScalar_fn_iff in Hal.
    destruct (allocScalar_eq_inv _ _ _ _ _ _ _ Hal) as [Ea Eb].
    subst M1 b5 d5.
    apply Store_fn_iff in Hs.
    exists (Datatypes.S f1).
    exact (init_none_ptr_ok f1 ty ats x5 rest G5 L5 M_5 L' M' M2
             (proj1 (NotInDomL_fn_iff _ _) Hn)
             (or_introl (proj1 (AttrIn_fn_iff _ _) Hp))
             Hs E1).
  - destruct IH as [f1 E1].
    apply AllocScalar_fn_iff in Hal.
    destruct (allocScalar_eq_inv _ _ _ _ _ _ _ Hal) as [Ea Eb].
    subst M1 b5 d5.
    assert (Hsr : setRank_fn M2 (freshBlock M_5) n5 = Ok M3).
    { apply setRank_fn_spec.
      exists kd, ats, bnds, ty, n1, mu, mem5.
      split; assumption. }
    apply Store_fn_iff in Hs.
    exists (Datatypes.S f1).
    exact (init_def_ok f1 ty ats n5 x5 rest G5 L5 M_5 L' M' M2 M3
             (proj1 (NotInDomL_fn_iff _ _) Hn)
             (or_introl (proj1 (AttrIn_fn_iff _ _) Hp))
             Hs Hsr E1).
  - destruct IH as [f1 E1].
    apply AllocScalar_fn_iff in Hal.
    destruct (allocScalar_eq_inv _ _ _ _ _ _ _ Hal) as [Ea Eb].
    subst M1 b5 d5.
    apply Store_fn_iff in Hs.
    exists (Datatypes.S f1).
    exact (init_none_ptr_ok f1 ty ats x5 rest G5 L5 M_5 L' M' M2
             (proj1 (NotInDomL_fn_iff _ _) Hn)
             (or_intror (proj1 (AttrIn_fn_iff _ _) Ha))
             Hs E1).
  - destruct IH as [f1 E1].
    apply AllocScalar_fn_iff in Hal.
    destruct (allocScalar_eq_inv _ _ _ _ _ _ _ Hal) as [Ea Eb].
    subst M1 b5 d5.
    assert (Hsr : setRank_fn M2 (freshBlock M_5) n5 = Ok M3).
    { apply setRank_fn_spec.
      exists kd, ats, bnds, ty, n1, mu, mem5.
      split; assumption. }
    apply Store_fn_iff in Hs.
    exists (Datatypes.S f1).
    exact (init_def_ok f1 ty ats n5 x5 rest G5 L5 M_5 L' M' M2 M3
             (proj1 (NotInDomL_fn_iff _ _) Hn)
             (or_intror (proj1 (AttrIn_fn_iff _ _) Ha))
             Hs Hsr E1).
  - destruct IH as [f1 E1].
    destruct (evalBounds_complete _ _ _ _ _ Heb) as [f2 E2].
    apply Alloc_fn_iff in Hal.
    destruct (alloc_eq_inv _ _ _ _ _ _ Hal) as [Ea Eb].
    subst M1 b5 d5.
    apply SetAttrs_fn_iff in Hsa.
    exists (Datatypes.S (Nat.max f1 f2)).
    assert (L1 : f1 <= Nat.max f1 f2) by apply Nat.le_max_l.
    assert (L2 : f2 <= Nat.max f1 f2) by apply Nat.le_max_r.
    pose proof (initDecls_mono _ _ _ _ _ _ _ L1 E1) as E1'.
    pose proof (evalBounds_mono _ _ _ _ _ _ _ L2 E2) as E2'.
    exact (init_arr_ok (Nat.max f1 f2) B5 ats bel x5 rest G5 L5 M_5 L' M' bnds M2
             (proj1 (NotInDomL_fn_iff _ _) Hn)
             (attrNotIn_true_in_false _ _ (proj1 (AttrNotIn_fn_iff _ _) Hp))
             (attrNotIn_true_in_false _ _ (proj1 (AttrNotIn_fn_iff _ _) Ha))
             E2' Hsa E1').
  - destruct IH as [f1 E1].
    destruct (eval_rv_complete _ _ _ _ _ Hev) as [f2 E2].
    apply AllocScalar_fn_iff in Hal.
    destruct (allocScalar_eq_inv _ _ _ _ _ _ _ Hal) as [Ea Eb].
    subst M1 b5 d5.
    apply Store_fn_iff in Hs.
    apply SetAttrs_fn_iff in Hsa.
    exists (Datatypes.S (Nat.max f1 f2)).
    assert (L1 : f1 <= Nat.max f1 f2) by apply Nat.le_max_l.
    assert (L2 : f2 <= Nat.max f1 f2) by apply Nat.le_max_r.
    pose proof (initDecls_mono _ _ _ _ _ _ _ L1 E1) as E1'.
    pose proof (eval_rv_mono _ _ _ _ _ _ _ L2 E2) as E2'.
    exact (init_withparam_ok (Nat.max f1 f2) ty ats x5 ex rest G5 L5 M_5 L' M'
             val M2 M3
             (proj1 (NotInDomL_fn_iff _ _) Hn)
             (attrNotIn_true_in_false _ _ (proj1 (AttrNotIn_fn_iff _ _) Hpar))
             E2' Hs Hsa E1').
  - destruct IH as [f1 E1].
    destruct (eval_rv_complete _ _ _ _ _ Hev) as [f2 E2].
    apply AllocScalar_fn_iff in Hal.
    destruct (allocScalar_eq_inv _ _ _ _ _ _ _ Hal) as [Ea Eb].
    subst M1 b5 d5.
    apply Store_fn_iff in Hs.
    apply SetAttrs_fn_iff in Hsa.
    apply Lock_fn_iff in Hl.
    exists (Datatypes.S (Nat.max f1 f2)).
    assert (L1 : f1 <= Nat.max f1 f2) by apply Nat.le_max_l.
    assert (L2 : f2 <= Nat.max f1 f2) by apply Nat.le_max_r.
    pose proof (initDecls_mono _ _ _ _ _ _ _ L1 E1) as E1'.
    pose proof (eval_rv_mono _ _ _ _ _ _ _ L2 E2) as E2'.
    exact (init_withparam_param_ok (Nat.max f1 f2) ty ats x5 ex rest G5 L5 M_5
             L' M' val M2 M3 M4
             (proj1 (NotInDomL_fn_iff _ _) Hn)
             (proj1 (AttrIn_fn_iff _ _) Hpar)
             E2' Hs Hsa Hl E1').
Qed.

Arguments copyOut_fn : simpl never.
Arguments assocval_fn : simpl never.
Arguments lookupTau_fn : simpl never.
Arguments lookupKind_fn : simpl never.
Arguments restrictTarget_fn : simpl never.
Arguments loopCond_fn : simpl never.
Arguments lookupSub_fn : simpl never.
Arguments lookupFun_fn : simpl never.
Arguments lookupL_fn : simpl never.
Arguments vlistToTrace_fn : simpl never.
Arguments vlistLen_fn : simpl never.
Arguments blCat_fn : simpl never.
Arguments Nat.leb : simpl never.
Arguments Nat.ltb : simpl never.

Definition EV (P : nat -> Prop) : Prop :=
  exists f0, forall f, f0 <= f -> P f.

Lemma ev_and : forall P Q : nat -> Prop,
  EV P -> EV Q -> EV (fun f => P f /\ Q f).
Proof.
  intros P Q HP HQ.
  destruct HP as [a Ha].
  destruct HQ as [b0 Hb].
  unfold EV.
  exists (Nat.max a b0).
  intros f Hf.
  split.
  - apply Ha. exact (Nat.le_trans _ _ _ (Nat.le_max_l a b0) Hf).
  - apply Hb. exact (Nat.le_trans _ _ _ (Nat.le_max_r a b0) Hf).
Qed.

Lemma ev_step : forall P Q : nat -> Prop,
  EV Q -> (forall f', Q f' -> P (Datatypes.S f')) -> EV P.
Proof.
  intros P Q HQ Hq.
  destruct HQ as [c Hc].
  unfold EV.
  exists (Datatypes.S c).
  intros f Hf.
  destruct f as [| f'].
  - inversion Hf.
  - apply le_S_n in Hf.
    apply Hq.
    apply Hc.
    exact Hf.
Qed.

Lemma ev_lv : forall l g env mm loc, EvalLV l g env mm loc ->
  EV (fun f => eval_lv f g env mm l = Ok loc).
Proof.
  intros l g env mm loc H.
  destruct (eval_lv_complete _ _ _ _ _ H) as [f1 E].
  unfold EV.
  exists f1.
  intros f Hf.
  exact (eval_lv_mono _ _ _ _ _ _ _ Hf E).
Qed.
Arguments ev_lv {l g env mm loc} _.

Lemma ev_rv : forall ex g env mm val, EvalRV ex g env mm val ->
  EV (fun f => eval_rv f g env mm ex = Ok val).
Proof.
  intros ex g env mm val H.
  destruct (eval_rv_complete _ _ _ _ _ H) as [f1 E].
  unfold EV.
  exists f1.
  intros f Hf.
  exact (eval_rv_mono _ _ _ _ _ _ _ Hf E).
Qed.
Arguments ev_rv {ex g env mm val} _.

Lemma ev_rvs : forall el g env mm vl, EvalRVS el g env mm vl ->
  EV (fun f => eval_rvs f g env mm el = Ok vl).
Proof.
  intros el g env mm vl H.
  destruct (eval_rvs_complete _ _ _ _ _ H) as [f1 E].
  unfold EV.
  exists f1.
  intros f Hf.
  exact (eval_rvs_mono _ _ _ _ _ _ _ Hf E).
Qed.
Arguments ev_rvs {el g env mm vl} _.

Lemma ev_bounds : forall bel g env mm bnds, EvalBounds bel g env mm bnds ->
  EV (fun f => evalBounds_fn f bel g env mm = Ok bnds).
Proof.
  intros bel g env mm bnds H.
  destruct (evalBounds_complete _ _ _ _ _ H) as [f1 E].
  unfold EV.
  exists f1.
  intros f Hf.
  exact (evalBounds_mono _ _ _ _ _ _ _ Hf E).
Qed.
Arguments ev_bounds {bel g env mm bnds} _.

Lemma ev_bind : forall g env mm pl el l1 l2 sm mm',
  BindParams g env mm pl el l1 l2 sm mm' ->
  EV (fun f => bindParams_fn f g env mm pl el = Ok (l1, l2, sm, mm')).
Proof.
  intros g env mm pl el l1 l2 sm mm' H.
  destruct (bindParams_complete _ _ _ _ _ _ _ _ _ H) as [f1 E].
  unfold EV.
  exists f1.
  intros f Hf.
  exact (bindParams_mono _ _ _ _ _ _ _ _ Hf E).
Qed.
Arguments ev_bind {g env mm pl el l1 l2 sm mm'} _.

Lemma ev_init : forall dl g env mm env' mm',
  InitDecls dl g env mm env' mm' ->
  EV (fun f => initDecls_fn f dl g env mm = Ok (env', mm')).
Proof.
  intros dl g env mm env' mm' H.
  destruct (initDecls_complete _ _ _ _ _ _ H) as [f1 E].
  unfold EV.
  exists f1.
  intros f Hf.
  exact (initDecls_mono _ _ _ _ _ _ _ Hf E).
Qed.
Arguments ev_init {dl g env mm env' mm'} _.

Lemma B_eqb_refl : forall b0, B_eqb b0 b0 = true.
Proof.
  intros b0. destruct b0; simpl; try reflexivity.
  apply Nat.eqb_refl.
Qed.

Lemma tau_eqb_refl : forall t, tau_eqb t t = true.
Proof.
  intros t.
  destruct t as [b0 | b0 | b0 | b0]; unfold tau_eqb; try cbv iota; apply B_eqb_refl.
Qed.

Lemma EvalRV_var_inv : forall x5 g env mm val,
  EvalRV (expr_LVal (lv_Var x5)) g env mm val ->
  exists b0 d0 b1 d1 n0,
    EvalLV (lv_Var x5) g env mm (ell_Loc b0 d0) /\
    ResolveLoc mm (ell_Loc b0 d0) (ell_Loc b1 d1) /\
    LookupRank mm b1 n0 /\ n0 = 0 /\ Load mm (ell_Loc b1 d1) val.
Proof.
  intros x5 g env mm val H.
  inversion H; subst.
  do 5 eexists.
  repeat split; first [ eassumption | reflexivity ].
Qed.

Lemma ScalarLhs_var_inv : forall x5 mm b0 d0,
  ScalarLhs (lv_Var x5) mm (ell_Loc b0 d0) -> LookupRank mm b0 0.
Proof.
  intros x5 mm b0 d0 H.
  inversion H; subst.
  assumption.
Qed.

Lemma sa_general : forall g env mm lv ex rest m' b5 d5 val b' d',
  (forall x1 x2, lv = lv_Var x1 -> ex = expr_LVal (lv_Var x2) -> False) ->
  EvalLV lv g env mm (ell_Loc b5 d5) ->
  EvalRV ex g env mm val ->
  ResolveLoc mm (ell_Loc b5 d5) (ell_Loc b' d') ->
  ScalarLhs lv mm (ell_Loc b' d') ->
  Store mm (ell_Loc b' d') val m' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_Assign lv ex) rest)
               = Ok (env, m', rest, o_Nil)).
Proof.
  intros g env mm lv ex rest m' b5 d5 val b' d' Hnot Hlv Hrv Hres Hsc Hst.
  apply ResolveLoc_fn_iff in Hres.
  apply ScalarLhs_fn_iff in Hsc.
  apply Store_fn_iff in Hst.
  refine (ev_step _ _ (ev_and _ _ (ev_lv Hlv) (ev_rv Hrv)) _).
  intros f' Hq.
  try cbv beta in Hq.
  destruct Hq as [E1 E2].
  try cbv beta.
  destruct lv as [x1 | x1 idxs]; destruct ex as [v0 | lvx | op e1 | e1 op e2];
    try (destruct lvx as [x2 | x2 idxs2]);
    try (exfalso; exact (Hnot _ _ eq_refl eq_refl));
    simpl; rewrite E1; simpl; rewrite E2; simpl; rewrite Hres; simpl;
    try rewrite Hsc; simpl; rewrite Hst; try reflexivity.
Qed.

Lemma sa_special : forall g env mm x1 x2 rest m' b5 d5 val b' d',
  EvalLV (lv_Var x1) g env mm (ell_Loc b5 d5) ->
  EvalRV (expr_LVal (lv_Var x2)) g env mm val ->
  ResolveLoc mm (ell_Loc b5 d5) (ell_Loc b' d') ->
  ScalarLhs (lv_Var x1) mm (ell_Loc b' d') ->
  Store mm (ell_Loc b' d') val m' ->
  EV (fun f => step_bl f g env mm
        (bl_Stmt (s_Assign (lv_Var x1) (expr_LVal (lv_Var x2))) rest)
        = Ok (env, m', rest, o_Nil)).
Proof.
  intros g env mm x1 x2 rest m' b5 d5 val b' d' H1 H2 H3 H4 H5.
  destruct (EvalRV_var_inv _ _ _ _ _ H2)
    as [b0 [d0 [b1 [d1 [n0 [Hl2 [Hr2 [Hk2 [Hz Hld]]]]]]]]].
  subst n0.
  pose proof (ScalarLhs_var_inv _ _ _ _ H4) as Hk1.
  apply LookupRank_fn_iff in Hk1.
  apply LookupRank_fn_iff in Hk2.
  apply ResolveLoc_fn_iff in H3.
  apply ResolveLoc_fn_iff in Hr2.
  apply ScalarLhs_fn_iff in H4.
  apply Store_fn_iff in H5.
  assert (Hleb : Nat.leb 1 0 = false) by reflexivity.
  refine (ev_step _ _ (ev_and _ _ (ev_lv H1)
            (ev_and _ _ (ev_lv Hl2) (ev_rv H2))) _).
  intros f' Hq.
  try cbv beta in Hq.
  destruct Hq as [E1 [E2 E3]].
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite E2. simpl.
  rewrite H3. simpl.
  rewrite Hr2. simpl.
  rewrite Hk1. simpl.
  rewrite Hk2. simpl.
  try rewrite Hleb. simpl.
  rewrite E3. simpl.
  rewrite H4. simpl.
  rewrite H5. try reflexivity.
Qed.

Lemma sa_assign : forall g env mm lv ex rest m' b5 d5 val b' d',
  EvalLV lv g env mm (ell_Loc b5 d5) ->
  EvalRV ex g env mm val ->
  ResolveLoc mm (ell_Loc b5 d5) (ell_Loc b' d') ->
  ScalarLhs lv mm (ell_Loc b' d') ->
  Store mm (ell_Loc b' d') val m' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_Assign lv ex) rest)
               = Ok (env, m', rest, o_Nil)).
Proof.
  intros g env mm lv ex rest m' b5 d5 val b' d' H1 H2 H3 H4 H5.
  destruct lv as [x1 | x1 idxs]; destruct ex as [v0 | lvx | op e1 | e1 op e2];
    try (destruct lvx as [x2 | x2 idxs2]).
  all: first
    [ ( eapply sa_special; eassumption )
    | ( eapply sa_general;
        [ intros x1' x2' E1' E2'; first [ discriminate E1' | discriminate E2' ]
        | eassumption | eassumption | eassumption | eassumption | eassumption ] ) ].
Qed.

Lemma sa_arrcopy : forall g env mm x5 x' rest m' b_5 d_5 b1 d1 b' d' b2 d2 n5,
  EvalLV (lv_Var x5) g env mm (ell_Loc b_5 d_5) ->
  EvalLV (lv_Var x') g env mm (ell_Loc b1 d1) ->
  ResolveLoc mm (ell_Loc b_5 d_5) (ell_Loc b' d') ->
  ResolveLoc mm (ell_Loc b1 d1) (ell_Loc b2 d2) ->
  LookupRank mm b' n5 -> n5 >= 1 -> LookupRank mm b2 n5 ->
  CopyOut mm (ell_Loc b2 d2) (ell_Loc b' d') m' ->
  EV (fun f => step_bl f g env mm
        (bl_Stmt (s_Assign (lv_Var x5) (expr_LVal (lv_Var x'))) rest)
        = Ok (env, m', rest, o_Nil)).
Proof.
  intros g env mm x5 x' rest m' b_5 d_5 b1 d1 b' d' b2 d2 n5 H1 H2 H3 H4 H5 H6 H7 H8.
  apply ResolveLoc_fn_iff in H3.
  apply ResolveLoc_fn_iff in H4.
  apply LookupRank_fn_iff in H5.
  apply LookupRank_fn_iff in H7.
  apply CopyOut_fn_iff in H8.
  destruct (ge1_facts n5 H6) as [_ [Hle _]].
  assert (Heq : Nat.eqb n5 n5 = true) by apply Nat.eqb_refl.
  refine (ev_step _ _ (ev_and _ _ (ev_lv H1) (ev_lv H2)) _).
  intros f' Hq.
  try cbv beta in Hq.
  destruct Hq as [E1 E2].
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite E2. simpl.
  rewrite H3. simpl.
  rewrite H4. simpl.
  rewrite H5. simpl.
  rewrite H7. simpl.
  rewrite Hle, Heq. simpl.
  rewrite H8. try reflexivity.
Qed.

Lemma sa_write : forall g env mm lv rest val,
  EvalRV (expr_LVal lv) g env mm val ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_Write lv) rest)
               = Ok (env, mm, rest, o_Cons val o_Nil)).
Proof.
  intros g env mm lv rest val Hrv.
  destruct lv as [x1 | x1 idxs].
  - destruct (EvalRV_var_inv _ _ _ _ _ Hrv)
      as [b0 [d0 [b1 [d1 [n0 [Hl [Hr [Hk [Hz Hld]]]]]]]]].
    subst n0.
    apply ResolveLoc_fn_iff in Hr.
    apply LookupRank_fn_iff in Hk.
    assert (Hl0 : Nat.leb 1 0 = false) by reflexivity.
    refine (ev_step _ _ (ev_and _ _ (ev_lv Hl) (ev_rv Hrv)) _).
    intros f' Hq.
    try cbv beta in Hq.
    destruct Hq as [E1 E2].
    try cbv beta.
    simpl.
    rewrite E1. simpl.
    rewrite Hr. simpl.
    rewrite Hk. simpl.
    try rewrite Hl0. simpl.
    rewrite E2. try reflexivity.
  - refine (ev_step _ _ (ev_rv Hrv) _).
    intros f' E.
    try cbv beta in E.
    try cbv beta.
    simpl.
    rewrite E. try reflexivity.
Qed.

Lemma sa_writearr : forall g env mm x5 rest o5 b5 d5 b' d' n5 vl,
  EvalLV (lv_Var x5) g env mm (ell_Loc b5 d5) ->
  ResolveLoc mm (ell_Loc b5 d5) (ell_Loc b' d') ->
  LookupRank mm b' n5 -> n5 >= 1 -> d' = 0 ->
  ArrayLoad mm (ell_Loc b' d') vl -> VlistTrace vl o5 ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_Write (lv_Var x5)) rest)
               = Ok (env, mm, rest, o5)).
Proof.
  intros g env mm x5 rest o5 b5 d5 b' d' n5 vl H1 H2 H3 H4 H5 H6 H7.
  subst d'.
  apply ResolveLoc_fn_iff in H2.
  apply LookupRank_fn_iff in H3.
  apply ArrayLoad_fn_iff in H6.
  apply VlistTrace_fn_iff in H7.
  destruct (ge1_facts n5 H4) as [_ [Hle _]].
  refine (ev_step _ _ (ev_lv H1) _).
  intros f' E1.
  try cbv beta in E1.
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite H2. simpl.
  rewrite H3. simpl.
  rewrite Hle. simpl.
  rewrite H6. simpl.
  rewrite H7. try reflexivity.
Qed.

Lemma sa_arrassign : forall g env mm x5 el rest m' vl b5 d5 b' d' n5 kd ats bnds ty mu n',
  EvalRVS el g env mm vl ->
  EvalLV (lv_Var x5) g env mm (ell_Loc b5 d5) ->
  ResolveLoc mm (ell_Loc b5 d5) (ell_Loc b' d') ->
  LookupRank mm b' n5 -> n5 >= 1 -> d' = 0 ->
  LookupMeta mm b' (meta_Meta kd ats bnds ty n5 mu) ->
  bplSize bnds = n' -> VlistLen vl n' ->
  Arraystore mm b' d' vl m' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_ArrAssign x5 el) rest)
               = Ok (env, m', rest, o_Nil)).
Proof.
  intros g env mm x5 el rest m' vl b5 d5 b' d' n5 kd ats bnds ty mu n'
         H1 H2 H3 H4 H5 H6 H7 H8 H9 H10.
  subst d'.
  apply ResolveLoc_fn_iff in H3.
  apply LookupRank_fn_iff in H4.
  apply LookupMeta_fn_iff in H7.
  apply VlistLen_fn_iff in H9.
  apply Arraystore_fn_iff in H10.
  rewrite bplSize_spec in H8.
  destruct (ge1_facts n5 H5) as [_ [_ Hlt]].
  assert (Heq : Nat.eqb (vlistLen_fn vl) (bplSize_fn bnds) = true)
    by (rewrite H9, H8; apply Nat.eqb_refl).
  refine (ev_step _ _ (ev_and _ _ (ev_rvs H1) (ev_lv H2)) _).
  intros f' Hq.
  try cbv beta in Hq.
  destruct Hq as [E1 E2].
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite E2. simpl.
  rewrite H3. simpl.
  rewrite H4. simpl.
  rewrite Hlt. simpl.
  rewrite H7. simpl.
  rewrite Heq. simpl.
  rewrite H10. try reflexivity.
Qed.

Lemma sa_ptrassign : forall g env mm lv1 lv2 rest m' b5 d5 b' d' ats val,
  EvalLV lv1 g env mm (ell_Loc b5 d5) ->
  EvalLV lv2 g env mm (ell_Loc b' d') ->
  LookupAttrs mm b5 ats -> AttrIn attr_Pointer ats ->
  Assocval mm (ell_Loc b' d') val ->
  Store mm (ell_Loc b5 d5) val m' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_PtrAssign lv1 lv2) rest)
               = Ok (env, m', rest, o_Nil)).
Proof.
  intros g env mm lv1 lv2 rest m' b5 d5 b' d' ats val H1 H2 H3 H4 H5 H6.
  apply LookupAttrs_fn_iff in H3.
  apply AttrIn_fn_iff in H4.
  pose proof (attrIn_notIn_false _ _ H4) as Hna.
  apply Assocval_fn_iff in H5.
  apply Store_fn_iff in H6.
  refine (ev_step _ _ (ev_and _ _ (ev_lv H1) (ev_lv H2)) _).
  intros f' Hq.
  try cbv beta in Hq.
  destruct Hq as [E1 E2].
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite E2. simpl.
  rewrite H3. simpl.
  rewrite Hna. simpl.
  rewrite H5. simpl.
  rewrite H6. try reflexivity.
Qed.

Lemma sa_if_true : forall g env mm cond th el rest rest' bb0,
  EvalRV cond g env mm (v_VLogical bb0) -> bb0 = true -> BlCat th rest rest' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_If cond th el) rest)
               = Ok (env, mm, rest', o_Nil)).
Proof.
  intros g env mm cond th el rest rest' bb0 H1 H2 H3.
  subst bb0.
  apply BlCat_fn_iff in H3.
  refine (ev_step _ _ (ev_rv H1) _).
  intros f' E.
  try cbv beta in E.
  try cbv beta.
  simpl.
  rewrite E. simpl.
  rewrite H3. try reflexivity.
Qed.

Lemma sa_if_false : forall g env mm cond th el rest rest' bb0,
  EvalRV cond g env mm (v_VLogical bb0) -> bb0 = false -> BlCat el rest rest' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_If cond th el) rest)
               = Ok (env, mm, rest', o_Nil)).
Proof.
  intros g env mm cond th el rest rest' bb0 H1 H2 H3.
  subst bb0.
  apply BlCat_fn_iff in H3.
  refine (ev_step _ _ (ev_rv H1) _).
  intros f' E.
  try cbv beta in E.
  try cbv beta.
  simpl.
  rewrite E. simpl.
  rewrite H3. try reflexivity.
Qed.

Lemma sa_do_true : forall g env mm var e1 e2 e3 body rest m' z1 z2 z3 mu0 go
    b5 d5 b' d' kd ats bnds ty rk m2,
  EvalRV e1 g env mm (v_VInt z1) -> EvalRV e2 g env mm (v_VInt z2) ->
  EvalRV e3 g env mm (v_VInt z3) ->
  loopCond z1 z2 z3 = Some go -> go = true ->
  EvalLV (lv_Var var) g env mm (ell_Loc b5 d5) ->
  ResolveLoc mm (ell_Loc b5 d5) (ell_Loc b' d') ->
  LookupMeta mm b' (meta_Meta kd ats bnds ty rk mu0) ->
  Store mm (ell_Loc b' d') (v_VInt z1) m2 -> Lock m2 b' m' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_Do var e1 e2 e3 body) rest)
     = Ok (env, m', bl_Runtime (rt_LoopGo var z1 z2 z3 body body mu0) rest, o_Nil)).
Proof.
  intros g env mm var e1 e2 e3 body rest m' z1 z2 z3 mu0 go
         b5 d5 b' d' kd ats bnds ty rk m2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10.
  subst go.
  apply loopCond_spec in H4.
  apply ResolveLoc_fn_iff in H7.
  apply LookupMeta_fn_iff in H8.
  apply Store_fn_iff in H9.
  apply Lock_fn_iff in H10.
  refine (ev_step _ _ (ev_and _ _ (ev_rv H1)
            (ev_and _ _ (ev_rv H2) (ev_and _ _ (ev_rv H3) (ev_lv H6)))) _).
  intros f' Hq.
  try cbv beta in Hq.
  destruct Hq as [E1 [E2 [E3 E4]]].
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite E2. simpl.
  rewrite E3. simpl.
  rewrite H4. simpl.
  rewrite E4. simpl.
  rewrite H7. simpl.
  rewrite H8. simpl.
  rewrite H9. simpl.
  rewrite H10. try reflexivity.
Qed.

Lemma sa_do_false : forall g env mm var e1 e2 e3 body rest m' z1 z2 z3 b5 d5 b' d',
  EvalRV e1 g env mm (v_VInt z1) -> EvalRV e2 g env mm (v_VInt z2) ->
  EvalRV e3 g env mm (v_VInt z3) ->
  loopCond z1 z2 z3 = Some false ->
  EvalLV (lv_Var var) g env mm (ell_Loc b5 d5) ->
  ResolveLoc mm (ell_Loc b5 d5) (ell_Loc b' d') ->
  Store mm (ell_Loc b' d') (v_VInt z1) m' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_Do var e1 e2 e3 body) rest)
               = Ok (env, m', rest, o_Nil)).
Proof.
  intros g env mm var e1 e2 e3 body rest m' z1 z2 z3 b5 d5 b' d'
         H1 H2 H3 H4 H5 H6 H7.
  apply loopCond_spec in H4.
  apply ResolveLoc_fn_iff in H6.
  apply Store_fn_iff in H7.
  refine (ev_step _ _ (ev_and _ _ (ev_rv H1)
            (ev_and _ _ (ev_rv H2) (ev_and _ _ (ev_rv H3) (ev_lv H5)))) _).
  intros f' Hq.
  try cbv beta in Hq.
  destruct Hq as [E1 [E2 [E3 E4]]].
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite E2. simpl.
  rewrite E3. simpl.
  rewrite H4. simpl.
  rewrite E4. simpl.
  rewrite H6. simpl.
  rewrite H7. try reflexivity.
Qed.

Lemma sa_loopgo_step : forall g env mm var z1 z2 z3 body s5 bl2 mu rest m' bl2' o5,
  EV (fun f => step_bl f g env mm (bl_Stmt s5 bl2) = Ok (env, m', bl2', o5)) ->
  EV (fun f => step_bl f g env mm
        (bl_Runtime (rt_LoopGo var z1 z2 z3 body (bl_Stmt s5 bl2) mu) rest)
        = Ok (env, m', bl_Runtime (rt_LoopGo var z1 z2 z3 body bl2' mu) rest, o5)).
Proof.
  intros g env mm var z1 z2 z3 body s5 bl2 mu rest m' bl2' o5 IH.
  refine (ev_step _ _ IH _).
  intros f' E.
  try cbv beta in E.
  try cbv beta.
  simpl.
  rewrite E. simpl.
  try reflexivity.
Qed.

Lemma sa_loopgo_steploop : forall g env mm var z1 z2 z3 body x' z4 z5 z6 bl3 bl4 mu'
    bl2 mu rest m' bl2' o5,
  EV (fun f => step_bl f g env mm
        (bl_Runtime (rt_LoopGo x' z4 z5 z6 bl3 bl4 mu') bl2)
        = Ok (env, m', bl2', o5)) ->
  EV (fun f => step_bl f g env mm
        (bl_Runtime (rt_LoopGo var z1 z2 z3 body
           (bl_Runtime (rt_LoopGo x' z4 z5 z6 bl3 bl4 mu') bl2) mu) rest)
        = Ok (env, m', bl_Runtime (rt_LoopGo var z1 z2 z3 body bl2' mu) rest, o5)).
Proof.
  intros g env mm var z1 z2 z3 body x' z4 z5 z6 bl3 bl4 mu' bl2 mu rest m' bl2' o5 IH.
  refine (ev_step _ _ IH _).
  intros f' E.
  try cbv beta in E.
  try cbv beta.
  simpl.
  rewrite E. simpl.
  try reflexivity.
Qed.

Lemma sa_loopgo_done : forall g env mm var z1 z2 z3 body rest m' mu b5 d5 b' d' z4,
  EvalLV (lv_Var var) g env mm (ell_Loc b5 d5) ->
  ResolveLoc mm (ell_Loc b5 d5) (ell_Loc b' d') ->
  SetMut mm b' mu m' -> z4 = (z1 + z3)%Z ->
  EV (fun f => step_bl f g env mm
        (bl_Runtime (rt_LoopGo var z1 z2 z3 body bl_Eps mu) rest)
        = Ok (env, m', bl_Stmt (s_Do var (expr_Val (v_VInt z4))
             (expr_Val (v_VInt z2)) (expr_Val (v_VInt z3)) body) rest, o_Nil)).
Proof.
  intros g env mm var z1 z2 z3 body rest m' mu b5 d5 b' d' z4 H1 H2 H3 H4.
  subst z4.
  apply ResolveLoc_fn_iff in H2.
  apply SetMut_fn_iff in H3.
  refine (ev_step _ _ (ev_lv H1) _).
  intros f' E1.
  try cbv beta in E1.
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite H2. simpl.
  rewrite H3. try reflexivity.
Qed.

Lemma sa_loopgo_exit : forall g env mm var z1 z2 z3 body cr rest m' mu b5 d5 b' d',
  EvalLV (lv_Var var) g env mm (ell_Loc b5 d5) ->
  ResolveLoc mm (ell_Loc b5 d5) (ell_Loc b' d') ->
  SetMut mm b' mu m' ->
  EV (fun f => step_bl f g env mm
        (bl_Runtime (rt_LoopGo var z1 z2 z3 body (bl_Exit cr) mu) rest)
        = Ok (env, m', rest, o_Nil)).
Proof.
  intros g env mm var z1 z2 z3 body cr rest m' mu b5 d5 b' d' H1 H2 H3.
  apply ResolveLoc_fn_iff in H2.
  apply SetMut_fn_iff in H3.
  refine (ev_step _ _ (ev_lv H1) _).
  intros f' E1.
  try cbv beta in E1.
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite H2. simpl.
  rewrite H3. try reflexivity.
Qed.

Lemma sa_loopgo_cycle : forall g env mm var z1 z2 z3 body cr rest m' mu b5 d5 b' d' z4,
  EvalLV (lv_Var var) g env mm (ell_Loc b5 d5) ->
  ResolveLoc mm (ell_Loc b5 d5) (ell_Loc b' d') ->
  SetMut mm b' mu m' -> z4 = (z1 + z3)%Z ->
  EV (fun f => step_bl f g env mm
        (bl_Runtime (rt_LoopGo var z1 z2 z3 body (bl_Cycle cr) mu) rest)
        = Ok (env, m', bl_Stmt (s_Do var (expr_Val (v_VInt z4))
             (expr_Val (v_VInt z2)) (expr_Val (v_VInt z3)) body) rest, o_Nil)).
Proof.
  intros g env mm var z1 z2 z3 body cr rest m' mu b5 d5 b' d' z4 H1 H2 H3 H4.
  subst z4.
  apply ResolveLoc_fn_iff in H2.
  apply SetMut_fn_iff in H3.
  refine (ev_step _ _ (ev_lv H1) _).
  intros f' E1.
  try cbv beta in E1.
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite H2. simpl.
  rewrite H3. try reflexivity.
Qed.

Lemma sa_allocate : forall g env mm var bel rest m' bnds b5 d5 ats B5 n5 m1 b' ats' m2 d',
  EvalBounds bel g env mm bnds ->
  EvalLV (lv_Var var) g env mm (ell_Loc b5 d5) ->
  LookupAttrs mm b5 ats -> AttrIn attr_Allocatable ats ->
  Load mm (ell_Loc b5 d5) v_VNull ->
  LookupTau mm b5 (tau_Alloc B5) ->
  LookupRank mm b5 n5 -> n5 >= 1 ->
  Alloc mm kind_Heap bnds B5 m1 b' ->
  RestrictTgt ats ats' -> SetAttrs m1 b' ats' m2 -> d' = 0 ->
  Store m2 (ell_Loc b5 d5) (v_VRef b' d') m' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_AllocateArray var bel) rest)
               = Ok (env, m', rest, o_Nil)).
Proof.
  intros g env mm var bel rest m' bnds b5 d5 ats B5 n5 m1 b' ats' m2 d'
         H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13.
  subst d'.
  apply LookupAttrs_fn_iff in H3.
  apply AttrIn_fn_iff in H4.
  pose proof (attrIn_notIn_false _ _ H4) as Hna.
  apply Load_fn_iff in H5.
  apply LookupTau_fn_iff in H6.
  apply LookupRank_fn_iff in H7.
  destruct (ge1_facts n5 H8) as [_ [_ Hlt]].
  apply Alloc_fn_iff in H9.
  destruct (alloc_eq_inv _ _ _ _ _ _ H9) as [Ea Eb].
  subst m1 b'.
  apply RestrictTgt_fn_iff in H10.
  apply SetAttrs_fn_iff in H11.
  apply Store_fn_iff in H13.
  refine (ev_step _ _ (ev_and _ _ (ev_bounds H1) (ev_lv H2)) _).
  intros f' Hq.
  try cbv beta in Hq.
  destruct Hq as [E1 E2].
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite E2. simpl.
  rewrite H3. simpl.
  rewrite Hna. simpl.
  rewrite H5. simpl.
  rewrite H6. simpl.
  rewrite H7. simpl.
  rewrite Hlt. simpl.
  rewrite H10. simpl.
  rewrite H11. simpl.
  rewrite H13. try reflexivity.
Qed.

Lemma sa_allocscalar : forall g env mm var rest m' b5 d5 ats B5 n5 ats' m1 b' d',
  EvalLV (lv_Var var) g env mm (ell_Loc b5 d5) ->
  LookupAttrs mm b5 ats -> AttrIn attr_Allocatable ats ->
  Load mm (ell_Loc b5 d5) v_VNull ->
  LookupTau mm b5 (tau_Alloc B5) ->
  LookupRank mm b5 n5 -> n5 = 0 ->
  RestrictTgt ats ats' ->
  AllocScalar mm kind_Heap ats' (tau_Base B5) mut_True m1 b' -> d' = 0 ->
  Store m1 (ell_Loc b5 d5) (v_VRef b' d') m' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_AllocateScalar var) rest)
               = Ok (env, m', rest, o_Nil)).
Proof.
  intros g env mm var rest m' b5 d5 ats B5 n5 ats' m1 b' d'
         H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  subst d'.
  subst n5.
  apply LookupAttrs_fn_iff in H2.
  apply AttrIn_fn_iff in H3.
  pose proof (attrIn_notIn_false _ _ H3) as Hna.
  apply Load_fn_iff in H4.
  apply LookupTau_fn_iff in H5.
  apply LookupRank_fn_iff in H6.
  apply RestrictTgt_fn_iff in H8.
  apply AllocScalar_fn_iff in H9.
  apply Store_fn_iff in H11.
  refine (ev_step _ _ (ev_lv H1) _).
  intros f' E1.
  try cbv beta in E1.
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite H2. simpl.
  rewrite Hna. simpl.
  rewrite H4. simpl.
  rewrite H5. simpl.
  rewrite H6. simpl.
  rewrite H8. simpl.
  destruct (allocScalar_eq_inv _ _ _ _ _ _ _ H9) as [Ea Eb].
  subst m1 b'.
  rewrite H11; try reflexivity.
Qed.

Lemma sa_dealloc : forall g env mm var rest m' b5 d5 ats b' d' m1,
  EvalLV (lv_Var var) g env mm (ell_Loc b5 d5) ->
  LookupAttrs mm b5 ats -> AttrIn attr_Allocatable ats ->
  Load mm (ell_Loc b5 d5) (v_VRef b' d') ->
  LookupKind mm b' kind_Heap -> Dealloc mm b' m1 ->
  Store m1 (ell_Loc b5 d5) v_VNull m' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_Deallocate var) rest)
               = Ok (env, m', rest, o_Nil)).
Proof.
  intros g env mm var rest m' b5 d5 ats b' d' m1 H1 H2 H3 H4 H5 H6 H7.
  apply LookupAttrs_fn_iff in H2.
  apply AttrIn_fn_iff in H3.
  pose proof (attrIn_notIn_false _ _ H3) as Hna.
  apply Load_fn_iff in H4.
  apply LookupKind_fn_iff in H5.
  apply Dealloc_fn_iff in H6.
  apply Store_fn_iff in H7.
  refine (ev_step _ _ (ev_lv H1) _).
  intros f' E1.
  try cbv beta in E1.
  try cbv beta.
  simpl.
  rewrite E1. simpl.
  rewrite H2. simpl.
  rewrite Hna. simpl.
  rewrite H4. simpl.
  rewrite H5. simpl.
  rewrite H6. simpl.
  rewrite H7. try reflexivity.
Qed.

Lemma sa_call : forall g env mm sub args rest m' o5 pl dl bl1 L1 L2 sm m0 L' m1 m2
    L3 L4 m3,
  LookupSub g sub (fbody_FBody pl dl bl1) ->
  BindParams g env mm pl args L1 L2 sm m0 ->
  InitDecls dl g L1 m0 L' m1 ->
  EV (fun f => run_bl f g L' m1 bl1 = Ok (L', m2, o5)) ->
  EnvMinus L' L1 L3 -> EnvUnion L2 L3 L4 -> FreeLocals L4 m2 m3 ->
  UnlockAll sm m3 m' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_Call sub args) rest)
               = Ok (env, m', rest, o5)).
Proof.
  intros g env mm sub args rest m' o5 pl dl bl1 L1 L2 sm m0 L' m1 m2 L3 L4 m3
         Hs Hb Hi IH Hm Hu Hf Hl.
  apply LookupSub_fn_iff in Hs.
  assert (Htd : teardown_fn L2 L1 L' sm m2 = Ok m').
  { apply teardown_fn_iff.
    exists L3, L4, m3.
    repeat split; assumption. }
  refine (ev_step _ _ (ev_and _ _ (ev_bind Hb)
            (ev_and _ _ (ev_init Hi) IH)) _).
  intros f' Hq.
  try cbv beta in Hq.
  destruct Hq as [E1 [E2 E3]].
  try cbv beta.
  simpl.
  rewrite Hs. simpl.
  rewrite E1. simpl.
  rewrite E2. simpl.
  rewrite E3. simpl.
  rewrite Htd. try reflexivity.
Qed.

Lemma sa_funcall : forall g env mm lv fn args rest m' o5 ty pl dl bl1 L1 L2 sm m0 L' m1
    b1 d1 ats b_5 d_5 b2 d2 m2 m3 L3 L4 m4 x5,
  LookupFun g fn ty (fbody_FBody pl dl bl1) ->
  BindParams g env mm pl args L1 L2 sm m0 ->
  InitDecls dl g L1 m0 L' m1 ->
  fn = x5 -> LookupL L' x5 (ell_Loc b1 d1) -> d1 = 0 ->
  LookupAttrs m1 b1 ats -> AttrNotIn attr_Pointer ats ->
  AttrNotIn attr_Allocatable ats -> LookupTau m1 b1 ty ->
  EvalLV lv g env m1 (ell_Loc b_5 d_5) ->
  ResolveLoc m1 (ell_Loc b_5 d_5) (ell_Loc b2 d2) ->
  LookupTau m1 b2 ty ->
  EV (fun f => run_bl f g L' m1 bl1 = Ok (L', m2, o5)) ->
  CopyOut m2 (ell_Loc b1 d1) (ell_Loc b2 d2) m3 ->
  EnvMinus L' L1 L3 -> EnvUnion L2 L3 L4 -> FreeLocals L4 m3 m4 ->
  UnlockAll sm m4 m' ->
  EV (fun f => step_bl f g env mm (bl_Stmt (s_FunCall lv fn args) rest)
               = Ok (env, m', rest, o5)).
Proof.
  intros g env mm lv fn args rest m' o5 ty pl dl bl1 L1 L2 sm m0 L' m1
         b1 d1 ats b_5 d_5 b2 d2 m2 m3 L3 L4 m4 x5
         H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 IH H14 H15 H16 H17 H18.
  subst x5.
  subst d1.
  apply LookupFun_fn_iff in H1.
  apply LookupL_fn_iff in H5.
  apply LookupAttrs_fn_iff in H7.
  apply AttrNotIn_fn_iff in H8.
  apply AttrNotIn_fn_iff in H9.
  apply attrNotIn_true_in_false in H8.
  apply attrNotIn_true_in_false in H9.
  apply LookupTau_fn_iff in H10.
  apply ResolveLoc_fn_iff in H12.
  apply LookupTau_fn_iff in H13.
  apply CopyOut_fn_iff in H14.
  assert (Hor : orb (attrIn_fn attr_Pointer ats)
                    (attrIn_fn attr_Allocatable ats) = false)
    by (rewrite H8, H9; reflexivity).
  assert (Htd : teardown_fn L2 L1 L' sm m3 = Ok m').
  { apply teardown_fn_iff.
    exists L3, L4, m4.
    repeat split; assumption. }
  refine (ev_step _ _ (ev_and _ _ (ev_bind H2)
            (ev_and _ _ (ev_init H3) (ev_and _ _ (ev_lv H11) IH))) _).
  intros f' Hq.
  try cbv beta in Hq.
  destruct Hq as [E1 [E2 [E3 E4]]].
  try cbv beta.
  simpl.
  rewrite H1. simpl.
  rewrite E1. simpl.
  rewrite E2. simpl.
  rewrite H5. simpl.
  rewrite H7. simpl.
  rewrite Hor. simpl.
  rewrite H10. simpl.
  rewrite (tau_eqb_refl ty). simpl.
  rewrite E3. simpl.
  rewrite H12. simpl.
  rewrite H13. simpl.
  rewrite (tau_eqb_refl ty). simpl.
  rewrite E4. simpl.
  rewrite H14. simpl.
  rewrite Htd. try reflexivity.
Qed.

Lemma sa_refl : forall g env mm,
  EV (fun f => run_bl f g env mm bl_Eps = Ok (env, mm, o_Nil)).
Proof.
  intros g env mm.
  unfold EV.
  exists 1.
  intros f Hf.
  destruct f as [| f'].
  - inversion Hf.
  - reflexivity.
Qed.

Lemma sa_run_step : forall g env mm bb env1 m1 bb1 o1 env' mm' o2 o3,
  Stmtbl g env mm bb env1 m1 bb1 o1 ->
  EV (fun f => step_bl f g env mm bb = Ok (env1, m1, bb1, o1)) ->
  EV (fun f => run_bl f g env1 m1 bb1 = Ok (env', mm', o2)) ->
  OAppend o1 o2 o3 ->
  EV (fun f => run_bl f g env mm bb = Ok (env', mm', o3)).
Proof.
  intros g env mm bb env1 m1 bb1 o1 env' mm' o2 o3 Hst IHs IHr Hap.
  assert (Hne : bb <> bl_Eps).
  { intro Heq. subst bb. inversion Hst. }
  apply OAppend_fn_iff in Hap.
  refine (ev_step _ _ (ev_and _ _ IHs IHr) _).
  intros f' Hq.
  try cbv beta in Hq.
  destruct Hq as [E1 E2].
  try cbv beta.
  rewrite run_step_eq; [ | exact Hne ].
  rewrite E1. simpl.
  rewrite E2. simpl.
  rewrite Hap. try reflexivity.
Qed.

Scheme Stmtbl_mut := Induction for Stmtbl Sort Prop
with StmtblStar_mut := Induction for StmtblStar Sort Prop.

Combined Scheme Stmtbl_mutind from Stmtbl_mut, StmtblStar_mut.

Theorem stmtbl_complete_aux :
  (forall g env mm bb env' mm' bb' out,
     Stmtbl g env mm bb env' mm' bb' out ->
     EV (fun f => step_bl f g env mm bb = Ok (env', mm', bb', out))) /\
  (forall g env mm bb env' mm' out,
     StmtblStar g env mm bb env' mm' out ->
     EV (fun f => run_bl f g env mm bb = Ok (env', mm', out))).
Proof.
  apply (Stmtbl_mutind
    (fun g env mm bb env' mm' bb' out _ =>
       EV (fun f => step_bl f g env mm bb = Ok (env', mm', bb', out)))
    (fun g env mm bb env' mm' out _ =>
       EV (fun f => run_bl f g env mm bb = Ok (env', mm', out)))).
  all: intros; try cbv beta in *.
  all: first
    [ ( eapply sa_assign; eassumption )
    | ( eapply sa_arrcopy; eassumption )
    | ( eapply sa_write; eassumption )
    | ( eapply sa_writearr; eassumption )
    | ( eapply sa_arrassign; eassumption )
    | ( eapply sa_ptrassign; eassumption )
    | ( eapply sa_if_true; eassumption )
    | ( eapply sa_if_false; eassumption )
    | ( eapply sa_do_true; eassumption )
    | ( eapply sa_do_false; eassumption )
    | ( eapply sa_loopgo_step; eassumption )
    | ( eapply sa_loopgo_steploop; eassumption )
    | ( eapply sa_loopgo_done; eassumption )
    | ( eapply sa_loopgo_exit; eassumption )
    | ( eapply sa_loopgo_cycle; eassumption )
    | ( eapply sa_allocate; eassumption )
    | ( eapply sa_allocscalar; eassumption )
    | ( eapply sa_dealloc; eassumption )
    | ( eapply sa_call; eassumption )
    | ( eapply sa_funcall; eassumption )
    | ( eapply sa_refl )
    | ( eapply sa_run_step; eassumption ) ].
Qed.

Theorem step_bl_complete : forall g env mm bb env' mm' bb' out,
  Stmtbl g env mm bb env' mm' bb' out ->
  exists fuel, step_bl fuel g env mm bb = Ok (env', mm', bb', out).
Proof.
  intros g env mm bb env' mm' bb' out H.
  destruct stmtbl_complete_aux as [Hs _].
  destruct (Hs _ _ _ _ _ _ _ _ H) as [f0 Hf].
  exists f0.
  apply Hf.
  apply Nat.le_refl.
Qed.

Theorem run_bl_complete : forall g env mm bb env' mm' out,
  StmtblStar g env mm bb env' mm' out ->
  exists fuel, run_bl fuel g env mm bb = Ok (env', mm', out).
Proof.
  intros g env mm bb env' mm' out H.
  destruct stmtbl_complete_aux as [_ Hr].
  destruct (Hr _ _ _ _ _ _ _ H) as [f0 Hf].
  exists f0.
  apply Hf.
  apply Nat.le_refl.
Qed.

Lemma run_prog_core_complete : forall dl bb gp L5 M1 mm out,
  InitDecls dl gp L_Empty M_Empty L5 M1 ->
  StmtblStar gp L5 M1 bb L5 mm out ->
  exists fuel,
    bind (initDecls_fn fuel dl gp L_Empty M_Empty) (fun id0 =>
      match id0 with
      | (env, m1) =>
          bind (run_bl fuel gp env m1 bb) (fun r0 =>
          match r0 with
          | (_, m', oc) => Ok (m', oc)
          end)
      end) = Ok (mm, out).
Proof.
  intros dl bb gp L5 M1 mm out Hi Hs.
  destruct (initDecls_complete _ _ _ _ _ _ Hi) as [f1 E1].
  destruct (run_bl_complete _ _ _ _ _ _ _ Hs) as [f2 E2].
  exists (Nat.max f1 f2).
  assert (L1 : f1 <= Nat.max f1 f2) by apply Nat.le_max_l.
  assert (L2 : f2 <= Nat.max f1 f2) by apply Nat.le_max_r.
  pose proof (initDecls_mono _ _ _ _ _ _ _ L1 E1) as E1'.
  pose proof (run_bl_mono _ _ _ _ _ _ _ L2 E2) as E2'.
  rewrite E1'.
  simpl.
  rewrite E2'.
  simpl.
  reflexivity.
Qed.

Theorem run_program_complete : forall pr mm out,
  Program pr mm out -> exists fuel, run_program fuel pr = Ok (mm, out).
Proof.
  intros pr mm out H.
  destruct H as
    [ x5 dl bb dfl M5 o5 G5 L5 M1 Hb Hi Hs
    | x5 dl bb M5 o5 L5 M1 Hi Hs ].
  - apply BuildProcs_fn_iff in Hb.
    subst G5.
    destruct (run_prog_core_complete dl bb (buildProcs_fn dfl) L5 M1 M5 o5 Hi Hs)
      as [fuel E].
    exists fuel.
    exact E.
  - destruct (run_prog_core_complete dl bb G_Empty L5 M1 M5 o5 Hi Hs)
      as [fuel E].
    exists fuel.
    exact E.
Qed.

(* ===================================================================== *)
(* 5. Corollaries                                                        *)
(* ===================================================================== *)

Corollary run_program_correct : forall pr mm out,
  Program pr mm out <-> exists fuel, run_program fuel pr = Ok (mm, out).
Proof.
  intros pr mm out. split.
  - exact (run_program_complete pr mm out).
  - intros [fuel H].
    exact (run_program_sound fuel pr mm out H).
Qed.

Definition fuelErr {A : Type} (r : res A) : bool :=
  match r with Err ErrFuel _ => true | _ => false end.

Definition stable {A : Type} (r1 r2 : res A) : Prop :=
  fuelErr r1 = true \/ r1 = r2.

Lemma stable_refl : forall (A : Type) (r : res A), stable r r.
Proof. intros A r. right. reflexivity. Qed.

Lemma bind_stable : forall (A B : Type) (r1 r2 : res A) (k1 k2 : A -> res B),
  stable r1 r2 ->
  (forall a, stable (k1 a) (k2 a)) ->
  stable (bind r1 k1) (bind r2 k2).
Proof.
  intros A B r1 r2 k1 k2 Hr Hk.
  destruct Hr as [Hf | Heq].
  - destruct r1 as [a | er out].
    + discriminate Hf.
    + left. exact Hf.
  - subst r2.
    destruct r1 as [a | er out].
    + exact (Hk a).
    + right. reflexivity.
Qed.

Lemma stable_if : forall (A : Type) (c : bool) (x1 x2 y1 y2 : res A),
  stable x1 y1 -> stable x2 y2 ->
  stable (if c then x1 else x2) (if c then y1 else y2).
Proof.
  intros A c x1 x2 y1 y2 H1 H2.
  destruct c; assumption.
Qed.

Lemma stable_let_pair : forall (A B C : Type) (p : A * B)
  (k1 k2 : A -> B -> res C),
  (forall a b, stable (k1 a b) (k2 a b)) ->
  stable (match p with (a, b) => k1 a b end)
         (match p with (a, b) => k2 a b end).
Proof.
  intros A B C [a b] k1 k2 H.
  exact (H a b).
Qed.

Lemma match_stable : forall (A B : Type) (r1 r2 : res A) (K1 K2 : A -> res B)
  (F : err -> o -> res B),
  (forall out, fuelErr (F ErrFuel out) = true) ->
  stable r1 r2 ->
  (forall a, stable (K1 a) (K2 a)) ->
  stable (match r1 with Ok a => K1 a | Err er out => F er out end)
         (match r2 with Ok a => K2 a | Err er out => F er out end).
Proof.
  intros A B r1 r2 K1 K2 F Hf Hr Hk.
  destruct Hr as [Hfe | Heq].
  - destruct r1 as [a | er out].
    + discriminate Hfe.
    + destruct er; try discriminate Hfe.
      left. exact (Hf out).
  - subst r2.
    destruct r1 as [a | er out].
    + exact (Hk a).
    + right. reflexivity.
Qed.

Lemma eval_stable_aux : forall fuel : nat,
  (forall (fuel' : nat) g env mm l, fuel <= fuel' ->
     stable (eval_lv fuel g env mm l) (eval_lv fuel' g env mm l)) /\
  (forall (fuel' : nat) g env mm ex, fuel <= fuel' ->
     stable (eval_rv fuel g env mm ex) (eval_rv fuel' g env mm ex)) /\
  (forall (fuel' : nat) g env mm el, fuel <= fuel' ->
     stable (eval_rvs fuel g env mm el) (eval_rvs fuel' g env mm el)).
Proof.
  induction fuel as [| f IH].
  - repeat split;
      intros fuel' g env mm x Hle;
      left; reflexivity.
  - destruct IH as [IHlv [IHrv IHrvs]].
    refine (conj _ (conj _ _)).
    + intros fuel' g env mm l Hle.
      destruct fuel' as [| f'].
      { exfalso. inversion Hle. }
      apply le_S_n in Hle.
      destruct l as [var | var idxs].
      * rewrite eval_lv_var, eval_lv_var.
        apply stable_refl.
      * rewrite eval_lv_arr, eval_lv_arr.
        apply bind_stable; [ apply IHlv; exact Hle | intro loc0; try cbv beta ].
        apply bind_stable; [ apply stable_refl | intro loc1; try cbv beta ].
        destruct loc1 as [bid off]; try cbv beta iota.
        apply bind_stable; [ apply stable_refl | intro rk; try cbv beta ].
        destruct (Nat.ltb rk 1); try cbv beta iota.
        { apply stable_refl. }
        apply bind_stable; [ apply stable_refl | intro mt; try cbv beta ].
        apply bind_stable; [ apply IHrvs; exact Hle | intro idxs_v; try cbv beta ].
        apply bind_stable; [ apply stable_refl | intro loc; try cbv beta ].
        apply stable_refl.
    + intros fuel' g env mm ex Hle.
      destruct fuel' as [| f'].
      { exfalso. inversion Hle. }
      apply le_S_n in Hle.
      destruct ex as [val | lvx | op e1 | e1 op e2].
      * rewrite eval_rv_val, eval_rv_val.
        apply stable_refl.
      * destruct lvx as [var | var idxs].
        -- rewrite eval_rv_var, eval_rv_var.
           apply bind_stable; [ apply IHlv; exact Hle | intro loc0; try cbv beta ].
           apply bind_stable; [ apply stable_refl | intro loc1; try cbv beta ].
           destruct loc1 as [bid off]; try cbv beta iota.
           apply bind_stable; [ apply stable_refl | intro rk; try cbv beta ].
           destruct (negb (Nat.eqb rk 0)); try cbv beta iota;
             apply stable_refl.
        -- rewrite eval_rv_arr, eval_rv_arr.
           apply bind_stable; [ apply IHlv; exact Hle | intro loc; try cbv beta ].
           apply stable_refl.
      * rewrite eval_rv_un, eval_rv_un.
        apply bind_stable; [ apply IHrv; exact Hle | intro v1; try cbv beta ].
        apply stable_refl.
      * rewrite eval_rv_bin, eval_rv_bin.
        apply bind_stable; [ apply IHrv; exact Hle | intro v1; try cbv beta ].
        apply bind_stable; [ apply IHrv; exact Hle | intro v2; try cbv beta ].
        apply stable_refl.
    + intros fuel' g env mm el Hle.
      destruct fuel' as [| f'].
      { exfalso. inversion Hle. }
      apply le_S_n in Hle.
      destruct el as [| e1 rest].
      * rewrite eval_rvs_nil, eval_rvs_nil.
        apply stable_refl.
      * rewrite eval_rvs_cons, eval_rvs_cons.
        apply bind_stable; [ apply IHrv; exact Hle | intro v1; try cbv beta ].
        apply bind_stable; [ apply IHrvs; exact Hle | intro vs; try cbv beta ].
        apply stable_refl.
Qed.

Lemma eval_lv_stable : forall f f' g env mm l, f <= f' ->
  stable (eval_lv f g env mm l) (eval_lv f' g env mm l).
Proof.
  intros f f' g env mm l Hle.
  destruct (eval_stable_aux f) as [H _].
  exact (H f' g env mm l Hle).
Qed.

Lemma eval_rv_stable : forall f f' g env mm ex, f <= f' ->
  stable (eval_rv f g env mm ex) (eval_rv f' g env mm ex).
Proof.
  intros f f' g env mm ex Hle.
  destruct (eval_stable_aux f) as [_ [H _]].
  exact (H f' g env mm ex Hle).
Qed.

Lemma eval_rvs_stable : forall f f' g env mm el, f <= f' ->
  stable (eval_rvs f g env mm el) (eval_rvs f' g env mm el).
Proof.
  intros f f' g env mm el Hle.
  destruct (eval_stable_aux f) as [_ [_ H]].
  exact (H f' g env mm el Hle).
Qed.

Lemma evalBounds_stable : forall fuel fuel' bel g env mm, fuel <= fuel' ->
  stable (evalBounds_fn fuel bel g env mm) (evalBounds_fn fuel' bel g env mm).
Proof.
  induction fuel as [| f IH]; intros fuel' bel g env mm Hle.
  - left. reflexivity.
  - destruct fuel' as [| f'].
    { exfalso. inversion Hle. }
    apply le_S_n in Hle.
    destruct bel as [| [e1 e2] rest].
    + simpl. apply stable_refl.
    + simpl.
      apply bind_stable; [ apply eval_rv_stable; exact Hle | intro v1; try cbv beta ].
      apply bind_stable; [ apply eval_rv_stable; exact Hle | intro v2; try cbv beta ].
      destruct v1 as [z1 | r1 | bv1 | cc1 | b1 d1 | | ];
      destruct v2 as [z2 | r2 | bv2 | cc2 | b2 d2 | | ];
      first
        [ apply stable_refl
        | ( apply bind_stable;
            [ apply IH; exact Hle | intro bb0; apply stable_refl ] ) ].
Qed.

Lemma ea_default_stable : forall f f' ex g env mm rest, f <= f' ->
  stable
    (if negb (notName_fn ex) then (fail ErrNoRule : res actlist)
     else bind (eval_rv f g env mm ex) (fun val =>
          Ok (actlist_Cons (act_Copy val) rest)))
    (if negb (notName_fn ex) then (fail ErrNoRule : res actlist)
     else bind (eval_rv f' g env mm ex) (fun val =>
          Ok (actlist_Cons (act_Copy val) rest))).
Proof.
  intros f f' ex g env mm rest Hle.
  destruct (negb (notName_fn ex)).
  - apply stable_refl.
  - apply bind_stable.
    + apply eval_rv_stable. exact Hle.
    + intro v1. apply stable_refl.
Qed.

Lemma ea_tail_stable : forall f f' p ex g env mm rest, f <= f' ->
  stable (ea_tail f p ex g env mm rest) (ea_tail f' p ex g env mm rest).
Proof.
  intros f f' p ex g env mm rest Hle.
  unfold ea_tail.
  destruct (copyIn_fn p).
  - destruct ex as [val | lvx | op e1 | e1 op e2].
    + cbv beta iota. apply ea_default_stable. exact Hle.
    + destruct lvx as [var | var idxs].
      * cbv beta iota.
        apply bind_stable.
        -- apply stable_refl.
        -- intro loc. try cbv beta.
           destruct (negb (matchRank_fn _ _ _ _)).
           ++ apply stable_refl.
           ++ apply bind_stable.
              ** apply eval_rv_stable. exact Hle.
              ** intro v1. apply stable_refl.
      * cbv beta iota. apply ea_default_stable. exact Hle.
    + cbv beta iota. apply ea_default_stable. exact Hle.
    + cbv beta iota. apply ea_default_stable. exact Hle.
  - destruct ex as [val | lvx | op e1 | e1 op e2].
    + cbv beta iota. apply stable_refl.
    + cbv beta iota.
      apply bind_stable.
      * apply eval_lv_stable. exact Hle.
      * intro loc0. try cbv beta zeta iota.
        destruct (negb (matchRank_fn _ _ _ _)).
        -- apply stable_refl.
        -- destruct (negb (dummyAttrsOK_fn _ _ _)).
           ++ apply stable_refl.
           ++ apply bind_stable.
              ** apply stable_refl.
              ** intro loc. apply stable_refl.
    + cbv beta iota. apply stable_refl.
    + cbv beta iota. apply stable_refl.
Qed.

Lemma evalActuals_stable : forall fuel fuel' pl el g env mm, fuel <= fuel' ->
  stable (evalActuals_fn fuel pl el g env mm)
         (evalActuals_fn fuel' pl el g env mm).
Proof.
  induction fuel as [| f IH]; intros fuel' pl el g env mm Hle.
  - left. reflexivity.
  - destruct fuel' as [| f'].
    { exfalso. inversion Hle. }
    apply le_S_n in Hle.
    destruct pl as [| p prest]; destruct el as [| ex erest].
    + simpl. apply stable_refl.
    + simpl. apply stable_refl.
    + simpl. apply stable_refl.
    + rewrite evalActuals_cons_eq.
      rewrite evalActuals_cons_eq.
      apply bind_stable.
      * apply IH. exact Hle.
      * intro rest. try cbv beta.
        apply ea_tail_stable. exact Hle.
Qed.

Lemma bindParams_stable : forall f f' g env mm pl el, f <= f' ->
  stable (bindParams_fn f g env mm pl el) (bindParams_fn f' g env mm pl el).
Proof.
  intros f f' g env mm pl el Hle.
  unfold bindParams_fn.
  cbv zeta.
  apply bind_stable.
  - apply evalActuals_stable. exact Hle.
  - intro al. apply stable_refl.
Qed.

Ltac stable_auto IH Hle :=
  repeat first
    [ exact (stable_refl _ _)
    | ( apply IH; exact Hle )
    | ( apply eval_rv_stable; exact Hle )
    | ( apply evalBounds_stable; exact Hle )
    | apply stable_if
    | ( apply stable_let_pair; intros ? ?; cbv beta )
    | ( apply bind_stable; [ | intro; try cbv beta ] )
    | ( match goal with
        | |- context [allocScalar_fn ?a ?b ?c ?d ?e] =>
            destruct (allocScalar_fn a b c d e) as [? ?]; try cbv iota
        end )
    | ( match goal with
        | |- context [alloc_fn ?a ?b ?c ?d] =>
            destruct (alloc_fn a b c d) as [? ?]; try cbv iota
        end ) ].

Lemma initDecls_stable : forall fuel fuel' dl g env mm, fuel <= fuel' ->
  stable (initDecls_fn fuel dl g env mm) (initDecls_fn fuel' dl g env mm).
Proof.
  intros fuel.
  induction fuel as [| f IH]; intros fuel' dl g env mm Hle.
  - left. reflexivity.
  - destruct fuel' as [| f'].
    { exfalso. inversion Hle. }
    apply le_S_n in Hle.
    destruct dl as [| d rest].
    + simpl. apply stable_refl.
    + destruct d as [ty ats sh var | ty ats sh var ex];
        destruct ty as [B1 | B1 | B1 | B1];
        destruct sh as [bel | rk | ];
        simpl; stable_auto IH Hle.
Qed.

Lemma bindParams_stable' : forall f f' g env mm pl el, f <= f' ->
  stable (bindParams_fn f g env mm pl el) (bindParams_fn f' g env mm pl el).
Proof. exact bindParams_stable. Qed.

Ltac step_stable_auto IHs IHr Hle :=
  repeat first
    [ apply stable_refl
    | ( apply bind_stable;
        [ first
            [ apply stable_refl
            | ( apply eval_lv_stable; exact Hle )
            | ( apply eval_rv_stable; exact Hle )
            | ( apply eval_rvs_stable; exact Hle )
            | ( apply evalBounds_stable; exact Hle )
            | ( apply bindParams_stable; exact Hle )
            | ( apply initDecls_stable; exact Hle )
            | ( apply IHs; exact Hle )
            | ( apply IHr; exact Hle ) ]
        | intro; try cbv beta ] )
    | ( apply match_stable;
        [ intro; reflexivity
        | first
            [ apply stable_refl
            | ( apply IHs; exact Hle )
            | ( apply IHr; exact Hle ) ]
        | intro; try cbv beta ] )
    | ( match goal with
        | |- context [match ?x with _ => _ end] =>
            match type of x with
            | res _ => fail
            | _ => destruct x
            end
        end ) ].

Lemma step_run_stable : forall fuel : nat,
  (forall fuel' g env mm bb, fuel <= fuel' ->
     stable (step_bl fuel g env mm bb) (step_bl fuel' g env mm bb)) /\
  (forall fuel' g env mm bb, fuel <= fuel' ->
     stable (run_bl fuel g env mm bb) (run_bl fuel' g env mm bb)).
Proof.
  induction fuel as [| f IH].
  - split;
      intros fuel' g env mm bb Hle;
      left; reflexivity.
  - destruct IH as [IHs IHr].
    split.
    + intros fuel' g env mm bb Hle.
      destruct fuel' as [| f'].
      { exfalso. inversion Hle. }
      apply le_S_n in Hle.
      simpl step_bl.
      step_stable_auto IHs IHr Hle.
    + intros fuel' g env mm bb Hle.
      destruct fuel' as [| f'].
      { exfalso. inversion Hle. }
      apply le_S_n in Hle.
      simpl run_bl.
      step_stable_auto IHs IHr Hle.
Qed.

Lemma run_bl_stable : forall f f' g env mm bb, f <= f' ->
  stable (run_bl f g env mm bb) (run_bl f' g env mm bb).
Proof.
  intros f f' g env mm bb Hle.
  destruct (step_run_stable f) as [_ H].
  exact (H f' g env mm bb Hle).
Qed.

Lemma run_program_stable : forall fuel fuel' pr, fuel <= fuel' ->
  stable (run_program fuel pr) (run_program fuel' pr).
Proof.
  intros fuel fuel' pr Hle.
  destruct pr as [mp].
  destruct mp as [x5 body].
  destruct body as [dl bb | dl bb dfl];
    unfold run_program; cbv iota beta zeta;
    (apply bind_stable;
      [ apply initDecls_stable; exact Hle
      | intro id0; destruct id0 as [env m1]; cbv iota beta;
        apply bind_stable;
          [ apply run_bl_stable; exact Hle
          | intro r0; destruct r0 as [[env2 m2] oc]; cbv iota beta;
            apply stable_refl ] ]).
Qed.

(* A non-fuel related error means the program is stuck*)
Theorem run_program_stuck : forall fuel pr er out,
  run_program fuel pr = Err er out ->
  er <> ErrFuel ->
  forall mm out', ~ Program pr mm out'.
Proof.
  intros fuel pr er out H Hne mm out' Hp.
  destruct (run_program_complete pr mm out' Hp) as [f0 E0].
  assert (L1 : fuel <= Nat.max fuel f0) by apply Nat.le_max_l.
  assert (L2 : f0 <= Nat.max fuel f0) by apply Nat.le_max_r.
  pose proof (run_program_mono f0 (Nat.max fuel f0) pr (mm, out') L2 E0) as E1.
  destruct (run_program_stable fuel (Nat.max fuel f0) pr L1) as [Hf | Heq].
  - rewrite H in Hf.
    destruct er; try discriminate Hf.
    exfalso. apply Hne. reflexivity.
  - rewrite H in Heq.
    rewrite E1 in Heq.
    discriminate Heq.
Qed.