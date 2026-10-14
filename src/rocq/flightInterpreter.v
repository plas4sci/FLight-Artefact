(* Reference interpreter for FLight.

Ott relations in flightnew.v are the spec. This file is the rocq part. 
a relation R is mirrored by R_fn. Processor operations remain
Parameter in flightnew.v and this file implements them under *_fn names so the
names do not clash with those Parameters. *)

Require Import flightnew.
Require Import Arith.
Require Import Bool.
Require Import List.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import QArith.Qround.

Open Scope nat_scope.

Inductive err : Set :=
| ErrUninitialised
| ErrNullDeref
| ErrUseAfterFree
| ErrBounds
| ErrDivZero
| ErrIntOverflow
| ErrWriteConstant
| ErrAllocState
| ErrTypeMismatch
| ErrArity
| ErrStrayControl
| ErrZeroStride
| ErrUnbound
| ErrNoRule
| ErrFuel.

Inductive res (A : Type) : Type :=
| Ok : A -> res A
| Err : err -> o -> res A.

Arguments Ok {A} _.
Arguments Err {A} _ _.

Definition fail {A : Type} (e : err) : res A := Err e o_Nil.

Definition ofOption {A : Type} (e : err) (r : option A) : res A :=
match r with
| None => Err e o_Nil
| Some a => Ok a
end.

Definition bind {A B : Type} (r : res A) (k : A -> res B) : res B :=
match r with
| Err e out => Err e out
| Ok a => k a
end.

Notation "'let*' x ':=' e 'in' k" := (bind e (fun x => k))
(at level 200, x pattern, e at level 100, k at level 200, right associativity).

Lemma eq_kind_dec : forall (k1 k2 : kind), {k1 = k2} + {k1 <> k2}.
Proof. decide equality. Defined.

Lemma eq_attr_dec : forall (a1 a2 : attr), {a1 = a2} + {a1 <> a2}.
Proof. decide equality. Defined.

Lemma eq_mut_dec : forall (m1 m2 : mut), {m1 = m2} + {m1 <> m2}.
Proof. decide equality. Defined.

(* Ott stores one value per element slot, so a delta is an element index.
sizeofB is unused by the live Ott rules; keep it 1 for the arrayLoc oracle. *)
Definition sizeofB_fn (base : B) : nat := 1.

Definition isArray_fn (ty : tau) : bool :=
match ty with
| tau_Arr _ => true
| _ => false
end.

Definition intMin : Z := (-2147483648)%Z.
Definition intMax : Z := 2147483647%Z.

Definition inIntRange (n : Z) : bool :=
andb (Z.leb intMin n) (Z.leb n intMax).

Definition qtrunc (r : Q) : Z :=
if Qle_bool 0 r then Qfloor r else Qceiling r.

Definition mkInt (n : Z) : res v :=
  if inIntRange n then Ok (v_VInt n) else fail ErrIntOverflow.

Definition evalUnOp_fn (op : op1) (val : v) : res v :=
match op, val with
| op1_Neg, v_VInt z1 => mkInt (Z.opp z1)
| op1_Neg, v_VReal r1 => Ok (v_VReal (Qopp r1))
| op1_Not, v_VLogical b1 => Ok (v_VLogical (negb b1))
| op1_ToInt, v_VInt z1 => Ok (v_VInt z1)
| op1_ToInt, v_VReal r1 => mkInt (qtrunc r1)
| op1_ToReal, v_VInt z1 => Ok (v_VReal (inject_Z z1))
| op1_ToReal, v_VReal r1 => Ok (v_VReal r1)
| _, _ => fail ErrTypeMismatch
end.

Definition qltb (q1 q2 : Q) : bool := negb (Qle_bool q2 q1).

Definition evalBinOp_fn (op : op2) (val1 val2 : v) : res v :=
match op, val1, val2 with
| op2_Add, v_VInt z1, v_VInt z2 => mkInt (Z.add z1 z2)
| op2_Sub, v_VInt z1, v_VInt z2 => mkInt (Z.sub z1 z2)
| op2_Mul, v_VInt z1, v_VInt z2 => mkInt (Z.mul z1 z2)
| op2_Div, v_VInt z1, v_VInt z2 =>
    if Z.eqb z2 0%Z then fail ErrDivZero else mkInt (Z.quot z1 z2)
| op2_Add, v_VReal r1, v_VReal r2 => Ok (v_VReal (Qplus r1 r2))
| op2_Sub, v_VReal r1, v_VReal r2 => Ok (v_VReal (Qminus r1 r2))
| op2_Mul, v_VReal r1, v_VReal r2 => Ok (v_VReal (Qmult r1 r2))
| op2_Div, v_VReal r1, v_VReal r2 =>
if Qeq_bool r2 0 then fail ErrDivZero else Ok (v_VReal (Qdiv r1 r2))
| op2_Eq, v_VInt z1, v_VInt z2 => Ok (v_VLogical (Z.eqb z1 z2))
| op2_Neq, v_VInt z1, v_VInt z2 => Ok (v_VLogical (negb (Z.eqb z1 z2)))
| op2_Lt, v_VInt z1, v_VInt z2 => Ok (v_VLogical (Z.ltb z1 z2))
| op2_Le, v_VInt z1, v_VInt z2 => Ok (v_VLogical (Z.leb z1 z2))
| op2_Gt, v_VInt z1, v_VInt z2 => Ok (v_VLogical (Z.ltb z2 z1))
| op2_Ge, v_VInt z1, v_VInt z2 => Ok (v_VLogical (Z.leb z2 z1))
| op2_Eq, v_VReal r1, v_VReal r2 => Ok (v_VLogical (Qeq_bool r1 r2))
| op2_Neq, v_VReal r1, v_VReal r2 => Ok (v_VLogical (negb (Qeq_bool r1 r2)))
| op2_Lt, v_VReal r1, v_VReal r2 => Ok (v_VLogical (qltb r1 r2))
| op2_Le, v_VReal r1, v_VReal r2 => Ok (v_VLogical (Qle_bool r1 r2))
| op2_Gt, v_VReal r1, v_VReal r2 => Ok (v_VLogical (qltb r2 r1))
| op2_Ge, v_VReal r1, v_VReal r2 => Ok (v_VLogical (Qle_bool r2 r1))
| op2_And, v_VLogical b1, v_VLogical b2 => Ok (v_VLogical (andb b1 b2))
| op2_Or, v_VLogical b1, v_VLogical b2 => Ok (v_VLogical (orb b1 b2))
| op2_Eq, v_VLogical b1, v_VLogical b2 => Ok (v_VLogical (Bool.eqb b1 b2))
| op2_Neq, v_VLogical b1, v_VLogical b2 => Ok (v_VLogical (negb (Bool.eqb b1 b2)))
| op2_Eq, v_VRef b1 d1, v_VRef b2 d2 =>
Ok (v_VLogical (andb (Nat.eqb b1 b2) (Nat.eqb d1 d2)))
| op2_Neq, v_VRef b1 d1, v_VRef b2 d2 =>
Ok (v_VLogical (negb (andb (Nat.eqb b1 b2) (Nat.eqb d1 d2))))
| op2_Eq, v_VNull, v_VNull => Ok (v_VLogical true)
| op2_Neq, v_VNull, v_VNull => Ok (v_VLogical false)
| op2_Eq, v_VNull, v_VRef _ _ => Ok (v_VLogical false)
| op2_Eq, v_VRef _ _, v_VNull => Ok (v_VLogical false)
| op2_Neq, v_VNull, v_VRef _ _ => Ok (v_VLogical true)
| op2_Neq, v_VRef _ _, v_VNull => Ok (v_VLogical true)
| _, _, _ => fail ErrTypeMismatch
end.

Definition loopCond_fn (z1 z2 z3 : z) : res bool :=
match Z.compare z3 0%Z with
| Eq => fail ErrZeroStride
| Gt => Ok (Z.leb z1 z2)
| Lt => Ok (Z.leb z2 z1)
end.

Fixpoint bplRank_fn (bnds : bpl) : nat :=
match bnds with
| bpl_Nil => 0
| bpl_Cons _ rest => Nat.succ (bplRank_fn rest)
end.

Definition extentOf (pr : bp) : nat :=
match pr with
| bp_Pair lo hi => Z.to_nat (Z.add (Z.sub hi lo) 1%Z)
end.

Fixpoint bplSize_fn (bnds : bpl) : nat :=
match bnds with
| bpl_Nil => 1
| bpl_Cons pr rest => extentOf pr * bplSize_fn rest
end.

Fixpoint arrayOffset (bnds : bpl) (vl : vlist) : res nat :=
match bnds, vl with
| bpl_Nil, vlist_Nil => Ok 0
| bpl_Cons (bp_Pair lo hi) restb, vlist_Cons (v_VInt idx) restv =>
if andb (Z.leb lo idx) (Z.leb idx hi)
then (let* inner := arrayOffset restb restv in
Ok (Z.to_nat (Z.sub idx lo)
+ Z.to_nat (Z.add (Z.sub hi lo) 1%Z) * inner))
else fail ErrBounds
| bpl_Cons _ _, vlist_Cons _ _ => fail ErrTypeMismatch
| bpl_Nil, vlist_Cons _ _ => fail ErrArity
| bpl_Cons _ _, vlist_Nil => fail ErrArity
end.

Definition arrayLoc_fn (bid : b) (off : delta) (mt : meta) (vl : vlist)
: res (b * delta) :=
match mt with
| meta_Meta _ _ bnds _ _ _ =>
let* k := arrayOffset bnds vl in
Ok (bid, off + k * sizeofB_fn B_Int)
end.

Fixpoint undefMem (count : nat) : mem :=
match count with
| 0 => mem_Empty
| Datatypes.S k => mem_Bind (undefMem k) k v_VUndef
end.

Fixpoint lookupL_fn (env : L) (var : x) : option ell :=
match env with
| L_Empty => None
| L_Bind rest x' loc => if Nat.eqb var x' then Some loc else lookupL_fn rest var
end.

Fixpoint inDomL_fn (env : L) (var : x) : bool :=
match env with
| L_Empty => false
| L_Bind rest x' _ => orb (Nat.eqb var x') (inDomL_fn rest var)
end.

Definition notInDomL_fn (env : L) (var : x) : bool := negb (inDomL_fn env var).

Fixpoint envUnion_fn (env1 env2 : L) : L :=
match env1 with
| L_Empty => env2
| L_Bind rest var loc => L_Bind (envUnion_fn rest env2) var loc
end.

Fixpoint envMinus_fn (env Lpar : L) : L :=
match env with
| L_Empty => L_Empty
| L_Bind rest var loc =>
if inDomL_fn Lpar var then envMinus_fn rest Lpar
else L_Bind (envMinus_fn rest Lpar) var loc
end.

Fixpoint memLookup_fn (cm : mem) (off : delta) : option v :=
match cm with
| mem_Empty => None
| mem_Bind rest d val => if Nat.eqb off d then Some val else memLookup_fn rest off
end.

Fixpoint inDomMem_fn (cm : mem) (off : delta) : bool :=
match cm with
| mem_Empty => false
| mem_Bind rest d _ => orb (Nat.eqb off d) (inDomMem_fn rest off)
end.

Fixpoint memUpdate_fn (cm : mem) (off : delta) (val : v) : mem :=
match cm with
| mem_Empty => mem_Bind mem_Empty off val
| mem_Bind rest d old =>
if Nat.eqb off d then mem_Bind rest d val else mem_Bind (memUpdate_fn rest off val) d old
end.

Fixpoint cellLookup_fn (mm : M) (bid : b) : option cell :=
match mm with
| M_Empty => None
| M_Bind rest b' cl => if Nat.eqb bid b' then Some cl else cellLookup_fn rest bid
end.

Fixpoint cellUpdate_fn (mm : M) (bid : b) (newcl : cell) : option M :=
match mm with
| M_Empty => None
| M_Bind rest b' cl =>
if Nat.eqb bid b' then Some (M_Bind rest bid newcl)
else match cellUpdate_fn rest bid newcl with
| None => None
| Some m' => Some (M_Bind m' b' cl)
end
end.

Fixpoint notInDomM_fn (mm : M) (bid : b) : bool :=
match mm with
| M_Empty => true
| M_Bind rest b' _ => andb (negb (Nat.eqb bid b')) (notInDomM_fn rest bid)
end.

Fixpoint attrInb (a : attr) (ats : attrset) : bool :=
match ats with
| attrset_Nil => false
| attrset_Cons a' rest =>
match eq_attr_dec a a' with
| left _ => true
| right _ => attrInb a rest
end
end.

Definition attrIn_fn (a : attr) (ats : attrset) : bool := attrInb a ats.
Definition attrNotIn_fn (a : attr) (ats : attrset) : bool := negb (attrInb a ats).

Definition lookupMeta_fn (mm : M) (bid : b) : option meta :=
match cellLookup_fn mm bid with
| Some (cell_Cell mt _) => Some mt
| None => None
end.

Definition lookupAttrs_fn (mm : M) (bid : b) : option attrset :=
match lookupMeta_fn mm bid with
| Some (meta_Meta _ ats _ _ _ _) => Some ats
| None => None
end.

Definition lookupRank_fn (mm : M) (bid : b) : option n :=
match lookupMeta_fn mm bid with
| Some (meta_Meta _ _ _ _ rk _) => Some rk
| None => None
end.

Definition lookupKind_fn (mm : M) (bid : b) : option kind :=
match lookupMeta_fn mm bid with
| Some (meta_Meta kd _ _ _ _ _) => Some kd
| None => None
end.

Definition lookupTau_fn (mm : M) (bid : b) : option tau :=
match lookupMeta_fn mm bid with
| Some (meta_Meta _ _ _ ty _ _) => Some ty
| None => None
end.

Definition lookupMut_fn (mm : M) (bid : b) : option mut :=
match lookupMeta_fn mm bid with
| Some (meta_Meta _ _ _ _ _ mu) => Some mu
| None => None
end.

Definition typeOK_fn (val : v) (ty : tau) : bool :=
match val, ty with
| v_VUndef, _ => true
| v_VInt _, tau_Base B_Int => true
| v_VInt _, tau_Arr B_Int => true
| v_VReal _, tau_Base B_Real => true
| v_VReal _, tau_Arr B_Real => true
| v_VLogical _, tau_Base B_Logical => true
| v_VLogical _, tau_Arr B_Logical => true
| v_VChar _, tau_Base (B_Char _) => true
| v_VChar _, tau_Arr (B_Char _) => true
| v_VRef _ _, tau_Ptr _ => true
| v_VNull, tau_Ptr _ => true
| v_VRef _ _, tau_Alloc _ => true
| v_VNull, tau_Alloc _ => true
| _, _ => false
end.

Definition B_eqb (t1 t2 : B) : bool :=
match t1, t2 with
| B_Int, B_Int => true
| B_Real, B_Real => true
| B_Logical, B_Logical => true
| B_Char n1, B_Char n2 => Nat.eqb n1 n2
| _, _ => false
end.

Definition tau_eqb (t1 t2 : tau) : bool :=
match t1, t2 with
| tau_Base b1, tau_Base b2 => B_eqb b1 b2
| tau_Arr b1, tau_Arr b2 => B_eqb b1 b2
| tau_Ptr b1, tau_Ptr b2 => B_eqb b1 b2
| tau_Alloc b1, tau_Alloc b2 => B_eqb b1 b2
| _, _ => false
end.

Definition load_fn (mm : M) (loc : ell) : res v :=
match loc with
| ell_Loc bid off =>
let* cl := ofOption ErrUnbound (cellLookup_fn mm bid) in
match cl with
| cell_Cell (meta_Meta kd ats _ _ _ _) cm =>
match kd with
| kind_Freed => fail ErrUseAfterFree
| _ =>
match memLookup_fn cm off with
| None => fail ErrUnbound
| Some v_VUndef =>
if orb (attrIn_fn attr_Pointer ats) (attrIn_fn attr_Allocatable ats)
then Ok v_VUndef else fail ErrUninitialised
| Some val => Ok val
end
end
end
end.

Definition store_fn (mm : M) (loc : ell) (val : v) : res M :=
match loc with
| ell_Loc bid off =>
let* cl := ofOption ErrUnbound (cellLookup_fn mm bid) in
match cl with
| cell_Cell (meta_Meta kd ats bnds ty rk mu) cm =>
match kd with
| kind_Freed => fail ErrUseAfterFree
| _ =>
if attrIn_fn attr_Parameter ats then fail ErrWriteConstant
else match mu with
| mut_False => fail ErrWriteConstant
| mut_True =>
if negb (typeOK_fn val ty) then fail ErrTypeMismatch
else if negb (inDomMem_fn cm off) then fail ErrUnbound
else ofOption ErrUnbound
(cellUpdate_fn mm bid
(cell_Cell (meta_Meta kd ats bnds ty rk mu) (memUpdate_fn cm off val)))
end
end
end
end.

Fixpoint vlistLen_fn (vl : vlist) : nat :=
match vl with
| vlist_Nil => 0
| vlist_Cons _ rest => Nat.succ (vlistLen_fn rest)
end.

Fixpoint arrayStore_fn (mm : M) (bid : b) (off : delta) (vl : vlist) : res M :=
match vl with
| vlist_Nil => Ok mm
| vlist_Cons val rest =>
let* m1 := store_fn mm (ell_Loc bid off) val in
arrayStore_fn m1 bid (Nat.succ off) rest
end.

Definition resolveLoc_fn (mm : M) (loc : ell) : res ell :=
match loc with
| ell_Loc bid off =>
let* cl := ofOption ErrUnbound (cellLookup_fn mm bid) in
match cl with
| cell_Cell (meta_Meta _ ats _ _ _ _) cm =>
if orb (attrIn_fn attr_Pointer ats) (attrIn_fn attr_Allocatable ats)
then match memLookup_fn cm off with
| Some (v_VRef b' d') => Ok (ell_Loc b' d')
| Some v_VNull => fail ErrNullDeref
| Some v_VUndef => fail ErrNullDeref
| Some _ => fail ErrTypeMismatch
| None => fail ErrUnbound
end
else Ok (ell_Loc bid off)
end
end.

Definition assocval_fn (mm : M) (loc : ell) : res v :=
  match loc with
  | ell_Loc bid off =>
    let* cl := ofOption ErrUnbound (cellLookup_fn mm bid) in
    match cl with
    | cell_Cell (meta_Meta _ ats _ _ _ _) cm =>
      if attrIn_fn attr_Pointer ats
      then match memLookup_fn cm off with
        | Some (v_VRef b' d') => Ok (v_VRef b' d')
        | Some v_VNull => Ok v_VNull
        | Some v_VUndef => Ok v_VUndef
        | Some _ => fail ErrTypeMismatch
        | None => fail ErrUnbound
        end
      else if andb (attrIn_fn attr_Target ats) (attrNotIn_fn attr_Allocatable ats)
      then Ok (v_VRef bid off)
      else if andb (attrIn_fn attr_Allocatable ats) (attrIn_fn attr_Target ats)
      then match memLookup_fn cm off with
        | Some (v_VRef b' d') => Ok (v_VRef b' d')
        | Some v_VNull => fail ErrNullDeref
        | _ => fail ErrNoRule
        end
      else fail ErrNoRule
    end
  end.

Definition dealloc_fn (mm : M) (bid : b) : res M :=
let* cl := ofOption ErrUnbound (cellLookup_fn mm bid) in
match cl with
| cell_Cell (meta_Meta kd ats bnds ty rk mu) cm =>
match kd with
| kind_Freed => fail ErrAllocState
| _ => ofOption ErrUnbound
(cellUpdate_fn mm bid (cell_Cell (meta_Meta kind_Freed ats bnds ty rk mu) cm))
end
end.

Definition setMut_fn (mm : M) (bid : b) (mu' : mut) : res M :=
let* cl := ofOption ErrUnbound (cellLookup_fn mm bid) in
match cl with
| cell_Cell (meta_Meta kd ats bnds ty rk _) cm =>
ofOption ErrUnbound
(cellUpdate_fn mm bid (cell_Cell (meta_Meta kd ats bnds ty rk mu') cm))
end.

Definition setAttrs_fn (mm : M) (bid : b) (ats' : attrset) : res M :=
let* cl := ofOption ErrUnbound (cellLookup_fn mm bid) in
match cl with
| cell_Cell (meta_Meta kd _ bnds ty rk mu) cm =>
ofOption ErrUnbound
(cellUpdate_fn mm bid (cell_Cell (meta_Meta kd ats' bnds ty rk mu) cm))
end.

Definition setRank_fn (mm : M) (bid : b) (rk : n) : res M :=
let* cl := ofOption ErrUnbound (cellLookup_fn mm bid) in
match cl with
| cell_Cell (meta_Meta kd ats bnds ty _ mu) cm =>
ofOption ErrUnbound
(cellUpdate_fn mm bid (cell_Cell (meta_Meta kd ats bnds ty rk mu) cm))
end.

Definition restrictTarget_fn (ats : attrset) : attrset :=
if attrIn_fn attr_Target ats then attrset_Cons attr_Target attrset_Nil else attrset_Nil.

Definition lock_fn (mm : M) (bid : b) : res M := setMut_fn mm bid mut_False.

Fixpoint notInS_fn (sm : S) (bid : b) : bool :=
match sm with
| S_Empty => true
| S_Bind rest b' _ => andb (negb (Nat.eqb bid b')) (notInS_fn rest bid)
end.

Fixpoint lookupS_fn (sm : S) (bid : b) : option mut :=
match sm with
| S_Empty => None
| S_Bind rest b' mu => if Nat.eqb bid b' then Some mu else lookupS_fn rest bid
end.

Definition lockIn_fn (sm : S) (mm : M) (bid : b) : res (S * M) :=
let* m1 := lock_fn mm bid in
if notInS_fn sm bid
then let* cl := ofOption ErrUnbound (cellLookup_fn mm bid) in
match cl with
| cell_Cell (meta_Meta _ _ _ _ _ mu) _ => Ok (S_Bind sm bid mu, m1)
end
else Ok (sm, m1).

Fixpoint unlockAll_fn (sm : S) (mm : M) : res M :=
match sm with
| S_Empty => Ok mm
| S_Bind rest bid mu =>
let* m1 := setMut_fn mm bid mu in
unlockAll_fn rest m1
end.

Definition allocScalar_fn (mm : M) (kd : kind) (ats : attrset) (ty : tau) (mu : mut)
: M * b :=
let bid := freshBlock mm in
(M_Bind mm bid
(cell_Cell (meta_Meta kd ats bpl_Nil ty 0 mut_True)
(mem_Bind mem_Empty 0 v_VUndef)),
bid).

Definition alloc_fn (mm : M) (kd : kind) (bnds : bpl) (base : B) : M * b :=
let bid := freshBlock mm in
let rk := bplRank_fn bnds in
let sz := bplSize_fn bnds in
(M_Bind mm bid
(cell_Cell (meta_Meta kd attrset_Nil bnds (tau_Arr base) rk mut_True)
(undefMem sz)),
bid).

Definition freeOne_fn (mm : M) (bid : b) : res M :=
let* ats := ofOption ErrUnbound (lookupAttrs_fn mm bid) in
if attrNotIn_fn attr_Allocatable ats then dealloc_fn mm bid
else match load_fn mm (ell_Loc bid 0) with
| Ok (v_VRef b' _) =>
let* m1 := dealloc_fn mm b' in
dealloc_fn m1 bid
| Ok v_VNull => dealloc_fn mm bid
| Ok _ => fail ErrTypeMismatch
| Err e out => Err e out
end.

Fixpoint freeLocals_fn (env : L) (mm : M) : res M :=
match env with
| L_Empty => Ok mm
| L_Bind rest _ (ell_Loc bid _) =>
let* m1 := freeOne_fn mm bid in
freeLocals_fn rest m1
end.

Fixpoint lookupFun_fn (g : G) (fn : f) : option (tau * fbody) :=
match g with
| G_Empty => None
| G_BindFun g' f' ty fb => if Nat.eqb fn f' then Some (ty, fb) else lookupFun_fn g' fn
| G_BindSub g' _ _ => lookupFun_fn g' fn
end.

Fixpoint lookupSub_fn (g : G) (sub : p) : option fbody :=
match g with
| G_Empty => None
| G_BindSub g' p' fb => if Nat.eqb sub p' then Some fb else lookupSub_fn g' sub
| G_BindFun g' _ _ _ => lookupSub_fn g' sub
end.

Fixpoint buildProcs_fn (dfl : defnlist) : G :=
match dfl with
| defnlist_Nil => G_Empty
| defnlist_Cons (D_FunDef fn _ ty fb) rest => G_BindFun (buildProcs_fn rest) fn ty fb
| defnlist_Cons (D_SubDef sub _ fb) rest => G_BindSub (buildProcs_fn rest) sub fb
end.

Fixpoint blCat_fn (bb1 bb2 : bl) : bl :=
match bb1 with
| bl_Eps => bb2
| bl_Stmt st rest => bl_Stmt st (blCat_fn rest bb2)
| bl_Exit rest => bl_Exit (blCat_fn rest bb2)
| bl_Cycle rest => bl_Cycle (blCat_fn rest bb2)
| bl_Runtime rt rest => bl_Runtime rt (blCat_fn rest bb2)
end.

Fixpoint oappend_fn (o1 o2 : o) : o :=
match o1 with
| o_Nil => o2
| o_Cons v rest => o_Cons v (oappend_fn rest o2)
end.

Definition prefixOut {A : Type} (out : o) (r : res A) : res A :=
match r with
| Ok a => Ok a
| Err e out' => Err e (oappend_fn out out')
end.

Fixpoint loadRange_fn (mm : M) (bid : b) (off : delta) (count : n) : res vlist :=
match count with
| 0 => Ok vlist_Nil
| Datatypes.S k =>
let* val := load_fn mm (ell_Loc bid off) in
let* rest := loadRange_fn mm bid (Nat.succ off) k in
Ok (vlist_Cons val rest)
end.

Definition arrayLoad_fn (mm : M) (loc : ell) : res vlist :=
match loc with
| ell_Loc bid off =>
if negb (Nat.eqb off 0) then fail ErrNoRule
else let* rk := ofOption ErrUnbound (lookupRank_fn mm bid) in
if Nat.ltb rk 1 then fail ErrNoRule
else let* mt := ofOption ErrUnbound (lookupMeta_fn mm bid) in
match mt with
| meta_Meta _ _ bnds _ _ _ =>
loadRange_fn mm bid 0 (bplSize_fn bnds)
end
end.

Fixpoint vlistToTrace_fn (vl : vlist) : o :=
match vl with
| vlist_Nil => o_Nil
| vlist_Cons val rest => o_Cons val (vlistToTrace_fn rest)
end.

Fixpoint undefVals_fn (count : n) : vlist :=
match count with
| 0 => vlist_Nil
| Datatypes.S k => vlist_Cons v_VUndef (undefVals_fn k)
end.

Definition copyOut_fn (mm : M) (src dst : ell) : res M :=
match src, dst with
| ell_Loc bs ds, ell_Loc bd dd =>
  let* rs := ofOption ErrUnbound (lookupRank_fn mm bs) in
  let* rd := ofOption ErrUnbound (lookupRank_fn mm bd) in
  if andb (Nat.eqb rs 0) (Nat.eqb rd 0)
  then (let* val := load_fn mm src in store_fn mm dst val)
  else if andb (Nat.leb 1 rs) (Nat.eqb rs rd)
  then (
    if andb (Nat.eqb ds 0) (Nat.eqb dd 0)
    then (
      let* mts := ofOption ErrUnbound (lookupMeta_fn mm bs) in
      let* mtd := ofOption ErrUnbound (lookupMeta_fn mm bd) in
      match mts, mtd with
      | meta_Meta _ _ bnds_s _ _ _, meta_Meta _ _ bnds_d _ _ _ =>
        if Nat.eqb (bplSize_fn bnds_s) (bplSize_fn bnds_d)
        then (let* vl := arrayLoad_fn mm src in arrayStore_fn mm bd dd vl)
        else fail ErrBounds
      end)
    else fail ErrNoRule)
  else fail ErrNoRule
end.

Definition copyIn_fn (p : param) : bool :=
match p with
| param_Param m_In _ ats osh_None _ =>
andb (attrNotIn_fn attr_Pointer ats) (attrNotIn_fn attr_Allocatable ats)
| _ => false
end.

Definition notName_fn (ex : e) : bool :=
match ex with
| expr_Val _ | expr_UnOp _ _ | expr_BinOp _ _ _ => true
| expr_LVal (lv_ArrAcc _ _) => true
| expr_LVal (lv_Var _) => false
end.

Definition matchRank_fn (sh : osh) (mm : M) (loc : ell) (ex : e) : bool :=
match sh, loc, ex with
| osh_None, _, expr_Val _ => true
| osh_None, _, expr_UnOp _ _ => true
| osh_None, _, expr_BinOp _ _ _ => true
| osh_None, _, expr_LVal (lv_ArrAcc _ _) => true
| osh_None, ell_Loc bid _, expr_LVal (lv_Var _) =>
match lookupRank_fn mm bid with
| Some 0 => true
| _ => false
end
| osh_Deferred nexp, ell_Loc bid off, expr_LVal (lv_Var _) =>
match lookupRank_fn mm bid with
| Some rk => andb (Nat.eqb rk nexp) (Nat.eqb off 0)
| None => false
end
| _, _, _ => false
end.

Definition dummyAttrsOK_fn (p : param) (mm : M) (loc : ell) : bool :=
match p, loc with
| param_Param _ _ ats _ _, ell_Loc bid _ =>
match lookupAttrs_fn mm bid with
| None => false
| Some ats' =>
andb
(orb (attrNotIn_fn attr_Pointer ats) (attrIn_fn attr_Pointer ats'))
(orb (attrNotIn_fn attr_Allocatable ats) (attrIn_fn attr_Allocatable ats'))
end
end.

Definition assocLoc_fn (p : param) (mm : M) (loc : ell) : res ell :=
match p with
| param_Param _ _ ats _ _ =>
if orb (attrIn_fn attr_Pointer ats) (attrIn_fn attr_Allocatable ats)
then Ok loc else resolveLoc_fn mm loc
end.

Definition ell_eqb (a b0 : ell) : bool :=
match a, b0 with
| ell_Loc b1 d1, ell_Loc b2 d2 => andb (Nat.eqb b1 b2) (Nat.eqb d1 d2)
end.

Definition isNonLv (ex : e) : bool :=
match ex with
| expr_Val _ | expr_UnOp _ _ | expr_BinOp _ _ _ => true
| expr_LVal _ => false
end.

Definition disjoint_fn (e1 e2 : e) (loc1 loc2 : ell) : bool :=
if orb (isNonLv e1) (isNonLv e2) then true
else if ell_eqb loc1 loc2 then false
else match e1, e2 with
| expr_LVal (lv_Var x1), expr_LVal (lv_Var x2) => negb (Nat.eqb x1 x2)
| expr_LVal (lv_Var x1), expr_LVal (lv_ArrAcc x2 _) => negb (Nat.eqb x1 x2)
| expr_LVal (lv_ArrAcc x1 _), expr_LVal (lv_Var x2) => negb (Nat.eqb x1 x2)
| expr_LVal (lv_ArrAcc _ _), expr_LVal (lv_ArrAcc _ _) => true
| _, _ => false
end.

Definition paramMode (p : param) : m :=
match p with param_Param md _ _ _ _ => md end.

Definition oneWritten_fn (p p' : param) : bool :=
match paramMode p, paramMode p' with
| m_Out, _ | m_InOut, _ | _, m_Out | _, m_InOut => true
| m_In, m_In => false
end.

Definition aliasable_fn (p : param) : bool :=
match p with
| param_Param md _ ats _ _ =>
orb (attrIn_fn attr_Pointer ats)
(andb (attrIn_fn attr_Target ats)
(match md with m_In => false | _ => true end))
end.

Fixpoint disjointAgainst_fn (p : param) (ex : e) (oe : oell)
(pl : paramlist) (el : elist) (oel : oellist) : bool :=
match pl, el, oel with
| paramlist_Nil, elist_Nil, oellist_Nil => true
| paramlist_Cons p' pl', elist_Cons e' el', oellist_Cons oe' oel' =>
if negb (disjointAgainst_fn p ex oe pl' el' oel') then false
else match oe, oe' with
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
end
| _, _, _ => false
end.

Fixpoint disjointArgs_fn (pl : paramlist) (el : elist) (oel : oellist) : bool :=
match pl, el, oel with
| paramlist_Nil, elist_Nil, oellist_Nil => true
| paramlist_Cons p pl', elist_Cons e el', oellist_Cons oe oel' =>
andb (disjointAgainst_fn p e oe pl' el' oel') (disjointArgs_fn pl' el' oel')
| _, _, _ => false
end.

Fixpoint actsToOells_fn (al : actlist) : oellist :=
match al with
| actlist_Nil => oellist_Nil
| actlist_Cons (act_Copy _) rest => oellist_Cons oell_None (actsToOells_fn rest)
| actlist_Cons (act_Alias _ loc) rest => oellist_Cons (oell_Some loc) (actsToOells_fn rest)
end.

Definition scalarLhs_fn (l : lv) (mm : M) (loc : ell) : bool :=
match l, loc with
| lv_ArrAcc _ _, _ => true
| lv_Var _, ell_Loc bid _ =>
match lookupRank_fn mm bid with
| Some 0 => true
| _ => false
end
end.

Fixpoint eval_lv (fuel : nat) (g : G) (env : L) (mm : M) (l : lv) {struct fuel} : res ell :=
match fuel with
| 0 => fail ErrFuel
| Datatypes.S fuel' =>
match l with
| lv_Var var => ofOption ErrUnbound (lookupL_fn env var)
| lv_ArrAcc var idxs =>
let* loc0 := eval_lv fuel' g env mm (lv_Var var) in
let* loc1 := resolveLoc_fn mm loc0 in
match loc1 with
| ell_Loc bid off =>
let* rk := ofOption ErrUnbound (lookupRank_fn mm bid) in
if Nat.ltb rk 1 then fail ErrNoRule
else let* mt := ofOption ErrUnbound (lookupMeta_fn mm bid) in
let* idxs_v := eval_rvs fuel' g env mm idxs in
let* loc := arrayLoc_fn bid off mt idxs_v in
match loc with
| (bid', off') => Ok (ell_Loc bid' off')
end
end
end
end
with eval_rv (fuel : nat) (g : G) (env : L) (mm : M) (ex : e) {struct fuel} : res v :=
match fuel with
| 0 => fail ErrFuel
| Datatypes.S fuel' =>
match ex with
| expr_Val val => Ok val
| expr_LVal (lv_Var var) =>
let* loc0 := eval_lv fuel' g env mm (lv_Var var) in
let* loc1 := resolveLoc_fn mm loc0 in
match loc1 with
| ell_Loc bid off =>
let* rk := ofOption ErrUnbound (lookupRank_fn mm bid) in
if negb (Nat.eqb rk 0) then fail ErrNoRule
else load_fn mm (ell_Loc bid off)
end
| expr_LVal (lv_ArrAcc var idxs) =>
let* loc := eval_lv fuel' g env mm (lv_ArrAcc var idxs) in
load_fn mm loc
| expr_UnOp op e1 =>
let* v1 := eval_rv fuel' g env mm e1 in
evalUnOp_fn op v1
| expr_BinOp e1 op e2 =>
let* v1 := eval_rv fuel' g env mm e1 in
let* v2 := eval_rv fuel' g env mm e2 in
evalBinOp_fn op v1 v2
end
end
with eval_rvs (fuel : nat) (g : G) (env : L) (mm : M) (el : elist) {struct fuel} : res vlist :=
match fuel with
| 0 => fail ErrFuel
| Datatypes.S fuel' =>
match el with
| elist_Nil => Ok vlist_Nil
| elist_Cons e1 rest =>
let* v1 := eval_rv fuel' g env mm e1 in
let* vs := eval_rvs fuel' g env mm rest in
Ok (vlist_Cons v1 vs)
end
end.

Fixpoint evalBounds_fn (fuel : nat) (bel : bexprlist) (g : G) (env : L) (mm : M)
: res bpl :=
match fuel with
| 0 => fail ErrFuel
| Datatypes.S fuel' =>
match bel with
| bexprlist_Nil => Ok bpl_Nil
| bexprlist_Cons (bexpr_Pair e1 e2) rest =>
let* v1 := eval_rv fuel' g env mm e1 in
let* v2 := eval_rv fuel' g env mm e2 in
match v1, v2 with
| v_VInt z1, v_VInt z2 =>
let* bnds := evalBounds_fn fuel' rest g env mm in
Ok (bpl_Cons (bp_Pair z1 z2) bnds)
| _, _ => fail ErrTypeMismatch
end
end
end.

Fixpoint evalActuals_fn (fuel : nat) (pl : paramlist) (el : elist)
(g : G) (env : L) (mm : M) : res actlist :=
match fuel with
| 0 => fail ErrFuel
| Datatypes.S fuel' =>
match pl, el with
| paramlist_Nil, elist_Nil => Ok actlist_Nil
| paramlist_Cons p prest, elist_Cons ex erest =>
let* rest := evalActuals_fn fuel' prest erest g env mm in
if copyIn_fn p then
match ex with
| expr_LVal (lv_Var var) =>
let* loc := ofOption ErrUnbound (lookupL_fn env var) in
if negb (matchRank_fn osh_None mm loc ex) then fail ErrTypeMismatch
else let* val := eval_rv fuel' g env mm ex in
Ok (actlist_Cons (act_Copy val) rest)
| _ =>
if negb (notName_fn ex) then fail ErrNoRule
else let* val := eval_rv fuel' g env mm ex in
Ok (actlist_Cons (act_Copy val) rest)
end
else
match ex with
| expr_LVal lv =>
let* loc0 := eval_lv fuel' g env mm lv in
let sh := match p with param_Param _ _ _ osh _ => osh end in
if negb (matchRank_fn sh mm loc0 ex) then fail ErrTypeMismatch
else if negb (dummyAttrsOK_fn p mm loc0) then fail ErrTypeMismatch
else let* loc := assocLoc_fn p mm loc0 in
Ok (actlist_Cons (act_Alias loc0 loc) rest)
| _ => fail ErrNoRule
end
| _, _ => fail ErrArity
end
end.

Definition bindHead (var : x) (loc : ell) (r : res (L * L * S * M))
  : res (L * L * S * M) :=
  match r with
  | Ok (l1, l2, s', m') => Ok (L_Bind l1 var loc, l2, s', m')
  | Err e out => Err e out
  end.

Fixpoint bindRest_fn (pl : paramlist) (al : actlist) (sm : S) (mm : M)
  : res (L * L * S * M) :=
  match pl, al with
  | paramlist_Nil, actlist_Nil => Ok (L_Empty, L_Empty, sm, mm)
  | paramlist_Cons (param_Param md ty ats sh var) prest,
    actlist_Cons act0 arest =>
    match md, sh, act0 with

    (* copy-in scalar: fresh locked temporary, bound in both L1 and L2 *)
    | m_In, osh_None, act_Copy val =>
        let '(m1, bid) := allocScalar_fn mm kind_Static attrset_Nil ty mut_True in
        let* m2 := store_fn m1 (ell_Loc bid 0) val in
        let* m3 := lock_fn m2 bid in
        let* r := bindRest_fn prest arest sm m3 in
        match r with
        | (l1, l2, s', m') =>
            Ok (L_Bind l1 var (ell_Loc bid 0),
                L_Bind l2 var (ell_Loc bid 0), s', m')
        end

    (* intent(in) by reference: pointer first, then allocatable, then
       assumed-shape; anything else has no rule *)
    | m_In, _, act_Alias _ (ell_Loc bid off) =>
        let loc := ell_Loc bid off in
        if attrIn_fn attr_Pointer ats then
          (let* sm1 := lockIn_fn sm mm bid in
           let '(s1, m1) := sm1 in
           bindHead var loc (bindRest_fn prest arest s1 m1))
        else if attrIn_fn attr_Allocatable ats then
          (match load_fn mm loc with
           | Ok (v_VRef b' d') =>
              if negb (Nat.eqb d' 0) then fail ErrNoRule
              else
                (let* sm1 := lockIn_fn sm mm bid in
                 let '(s1, m1) := sm1 in
                 let* sm2 := lockIn_fn s1 m1 b' in
                 let '(s2, m2) := sm2 in
                 bindHead var loc (bindRest_fn prest arest s2 m2))
           | Ok v_VNull =>
              (let* sm1 := lockIn_fn sm mm bid in
               let '(s1, m1) := sm1 in
               bindHead var loc (bindRest_fn prest arest s1 m1))
           | Ok _ => fail ErrTypeMismatch
           | Err e out => Err e out
           end)
        else
          (match sh with
           | osh_Deferred _ =>
              (let* sm1 := lockIn_fn sm mm bid in
               let '(s1, m1) := sm1 in
               bindHead var loc (bindRest_fn prest arest s1 m1))
           | _ => fail ErrNoRule
           end)

    (* intent(inout): just alias *)
    | m_InOut, _, act_Alias _ loc =>
        bindHead var loc (bindRest_fn prest arest sm mm)

    (* intent(out) by reference: pointer first, then allocatable, then shape *)
    | m_Out, _, act_Alias _ (ell_Loc bid off) =>
        let loc := ell_Loc bid off in
        if attrIn_fn attr_Pointer ats then
          (let* m1 := store_fn mm loc v_VUndef in
           bindHead var loc (bindRest_fn prest arest sm m1))
        else if attrIn_fn attr_Allocatable ats then
          (match load_fn mm loc with
           | Ok (v_VRef b' d') =>
              if negb (Nat.eqb d' 0) then fail ErrNoRule
              else
                (let* m1 := dealloc_fn mm b' in
                 let* m2 := store_fn m1 loc v_VNull in
                 bindHead var loc (bindRest_fn prest arest sm m2))
           | Ok v_VNull =>
               bindHead var loc (bindRest_fn prest arest sm mm)
           | Ok _ => fail ErrTypeMismatch
           | Err e out => Err e out
           end)
        else
          (match sh with
           | osh_None =>
              (let* m1 := store_fn mm loc v_VUndef in
               bindHead var loc (bindRest_fn prest arest sm m1))
           | osh_Deferred _ =>
               (let* rk := ofOption ErrUnbound (lookupRank_fn mm bid) in
                if Nat.ltb rk 1 then fail ErrNoRule
                else
                  (let* mt := ofOption ErrUnbound (lookupMeta_fn mm bid) in
                   match mt with
                   | meta_Meta _ _ bnds _ _ _ =>
                       let* m1 := arrayStore_fn mm bid 0
                                    (undefVals_fn (bplSize_fn bnds)) in
                       bindHead var loc (bindRest_fn prest arest sm m1)
                   end))
           | osh_Explicit _ => fail ErrNoRule
           end)

    | _, _, _ => fail ErrNoRule
    end
  | _, _ => fail ErrArity
  end.

Definition bindParams_fn (fuel : nat) (g : G) (env : L) (mm : M)
(pl : paramlist) (el : elist) : res (L * L * S * M) :=
let* al := evalActuals_fn fuel pl el g env mm in
let oel := actsToOells_fn al in
if negb (disjointArgs_fn pl el oel) then fail ErrNoRule
else bindRest_fn pl al S_Empty mm.

Fixpoint initDecls_fn (fuel : nat) (dl : decllist) (g : G) (env : L) (mm : M)
: res (L * M) :=
match fuel with
| 0 => fail ErrFuel
| Datatypes.S fuel' =>
match dl with
| decllist_Nil => Ok (env, mm)
| decllist_Cons (decl_Var ty ats osh_None var) rest =>
if negb (notInDomL_fn env var) then fail ErrNoRule
else if attrIn_fn attr_Pointer ats then
let '(m1, bid) := allocScalar_fn mm kind_Static ats ty mut_True in
let* m2 := store_fn m1 (ell_Loc bid 0) v_VNull in
initDecls_fn fuel' rest g (L_Bind env var (ell_Loc bid 0)) m2
else if attrIn_fn attr_Allocatable ats then
let '(m1, bid) := allocScalar_fn mm kind_Static ats ty mut_True in
let* m2 := store_fn m1 (ell_Loc bid 0) v_VNull in
initDecls_fn fuel' rest g (L_Bind env var (ell_Loc bid 0)) m2
else if attrIn_fn attr_Parameter ats then fail ErrNoRule
else
let '(m1, bid) := allocScalar_fn mm kind_Static ats ty mut_True in
initDecls_fn fuel' rest g (L_Bind env var (ell_Loc bid 0)) m1
| decllist_Cons (decl_Var ty ats (osh_Deferred rk) var) rest =>
if negb (notInDomL_fn env var) then fail ErrNoRule
else if orb (attrIn_fn attr_Pointer ats) (attrIn_fn attr_Allocatable ats)
then
let '(m1, bid) := allocScalar_fn mm kind_Static ats ty mut_True in
let* m2 := store_fn m1 (ell_Loc bid 0) v_VNull in
let* m3 := setRank_fn m2 bid rk in
initDecls_fn fuel' rest g (L_Bind env var (ell_Loc bid 0)) m3
else fail ErrNoRule
| decllist_Cons (decl_Var (tau_Arr base) ats (osh_Explicit bel) var) rest =>
if negb (notInDomL_fn env var) then fail ErrNoRule
else if orb (attrIn_fn attr_Pointer ats) (attrIn_fn attr_Allocatable ats)
then fail ErrNoRule
else
let* bnds := evalBounds_fn fuel' bel g env mm in
let '(m1, bid) := alloc_fn mm kind_Static bnds base in
let* m2 := setAttrs_fn m1 bid ats in
initDecls_fn fuel' rest g (L_Bind env var (ell_Loc bid 0)) m2
| decllist_Cons (decl_Var _ _ (osh_Explicit _) _) _ => fail ErrNoRule
| decllist_Cons (decl_WithParam ty ats osh_None var ex) rest =>
if negb (notInDomL_fn env var) then fail ErrNoRule
else
let '(m1, bid) := allocScalar_fn mm kind_Static attrset_Nil ty mut_True in
let* val := eval_rv fuel' g env m1 ex in
let* m2 := store_fn m1 (ell_Loc bid 0) val in
let* m3 := setAttrs_fn m2 bid ats in
if attrIn_fn attr_Parameter ats then
let* m4 := lock_fn m3 bid in
initDecls_fn fuel' rest g (L_Bind env var (ell_Loc bid 0)) m4
else initDecls_fn fuel' rest g (L_Bind env var (ell_Loc bid 0)) m3
| decllist_Cons (decl_WithParam _ _ _ _ _) _ => fail ErrNoRule
end
end.

Definition teardown_fn (Lloc Lpar L' : L) (sm : S) (mm : M) : res M :=
let Ldiff := envMinus_fn L' Lpar in
let Lfree := envUnion_fn Lloc Ldiff in
let* m3 := freeLocals_fn Lfree mm in
unlockAll_fn sm m3.

Fixpoint step_bl (fuel : nat) (g : G) (env : L) (mm : M) (bb : bl) {struct fuel}
: res (L * M * bl * o) :=
(match fuel with
| 0 => fail ErrFuel
| Datatypes.S fuel' =>
match bb with
| bl_Eps => fail ErrNoRule
| bl_Exit _ | bl_Cycle _ => fail ErrStrayControl
| bl_Stmt (s_Assign (lv_Var x1) (expr_LVal (lv_Var x2))) rest =>
let* locL := eval_lv fuel' g env mm (lv_Var x1) in
let* locR := eval_lv fuel' g env mm (lv_Var x2) in
let* locL' := resolveLoc_fn mm locL in
let* locR' := resolveLoc_fn mm locR in
match locL', locR' with
| ell_Loc bidL _, ell_Loc bidR _ =>
let* rl := ofOption ErrUnbound (lookupRank_fn mm bidL) in
let* rr := ofOption ErrUnbound (lookupRank_fn mm bidR) in
if andb (Nat.leb 1 rl) (Nat.eqb rl rr)
then let* m' := copyOut_fn mm locR' locL' in Ok (env, m', rest, o_Nil)
else
let* val := eval_rv fuel' g env mm (expr_LVal (lv_Var x2)) in
if negb (scalarLhs_fn (lv_Var x1) mm locL') then fail ErrNoRule
else let* m' := store_fn mm locL' val in Ok (env, m', rest, o_Nil)
end
| bl_Stmt (s_Assign lv ex) rest =>
let* loc0 := eval_lv fuel' g env mm lv in
let* val := eval_rv fuel' g env mm ex in
let* loc := resolveLoc_fn mm loc0 in
if negb (scalarLhs_fn lv mm loc) then fail ErrNoRule
else let* m' := store_fn mm loc val in Ok (env, m', rest, o_Nil)
| bl_Stmt (s_Write (lv_Var var)) rest =>
let* loc0 := eval_lv fuel' g env mm (lv_Var var) in
let* loc := resolveLoc_fn mm loc0 in
match loc with
| ell_Loc bid off =>
let* rk := ofOption ErrUnbound (lookupRank_fn mm bid) in
if Nat.leb 1 rk then
if negb (Nat.eqb off 0) then fail ErrNoRule
else let* vl := arrayLoad_fn mm loc in
Ok (env, mm, rest, vlistToTrace_fn vl)
else
let* val := eval_rv fuel' g env mm (expr_LVal (lv_Var var)) in
Ok (env, mm, rest, o_Cons val o_Nil)
end
| bl_Stmt (s_Write lv) rest =>
let* val := eval_rv fuel' g env mm (expr_LVal lv) in
Ok (env, mm, rest, o_Cons val o_Nil)
| bl_Stmt (s_ArrAssign var el) rest =>
let* vl := eval_rvs fuel' g env mm el in
let* loc0 := eval_lv fuel' g env mm (lv_Var var) in
let* loc := resolveLoc_fn mm loc0 in
match loc with
| ell_Loc bid off =>
let* rk := ofOption ErrUnbound (lookupRank_fn mm bid) in
if Nat.ltb rk 1 then fail ErrNoRule
else if negb (Nat.eqb off 0) then fail ErrNoRule
else let* mt := ofOption ErrUnbound (lookupMeta_fn mm bid) in
match mt with
| meta_Meta _ _ bnds _ _ _ =>
if negb (Nat.eqb (vlistLen_fn vl) (bplSize_fn bnds)) then fail ErrArity
else let* m' := arrayStore_fn mm bid off vl in Ok (env, m', rest, o_Nil)
end
end
| bl_Stmt (s_PtrAssign lv1 lv2) rest =>
let* loc1 := eval_lv fuel' g env mm lv1 in
let* loc2 := eval_lv fuel' g env mm lv2 in
match loc1 with
| ell_Loc bid _ =>
let* ats := ofOption ErrUnbound (lookupAttrs_fn mm bid) in
if attrNotIn_fn attr_Pointer ats then fail ErrNoRule
else let* val := assocval_fn mm loc2 in
let* m' := store_fn mm loc1 val in Ok (env, m', rest, o_Nil)
end
| bl_Stmt (s_If cond th el) rest =>
let* val := eval_rv fuel' g env mm cond in
match val with
| v_VLogical true => Ok (env, mm, blCat_fn th rest, o_Nil)
| v_VLogical false => Ok (env, mm, blCat_fn el rest, o_Nil)
| _ => fail ErrTypeMismatch
end
| bl_Stmt (s_Do var e1 e2 e3 body) rest =>
let* v1 := eval_rv fuel' g env mm e1 in
let* v2 := eval_rv fuel' g env mm e2 in
let* v3 := eval_rv fuel' g env mm e3 in
match v1, v2, v3 with
| v_VInt z1, v_VInt z2, v_VInt z3 =>
let* go := loopCond_fn z1 z2 z3 in
let* loc0 := eval_lv fuel' g env mm (lv_Var var) in
let* loc := resolveLoc_fn mm loc0 in
match loc with
| ell_Loc bid' off' =>
if go then
let* mt := ofOption ErrUnbound (lookupMeta_fn mm bid') in
match mt with
| meta_Meta _ _ _ _ _ mu0 =>
let* m2 := store_fn mm (ell_Loc bid' off') (v_VInt z1) in
let* m' := lock_fn m2 bid' in
Ok (env, m', bl_Runtime (rt_LoopGo var z1 z2 z3 body body mu0) rest, o_Nil)
end
else
let* m' := store_fn mm (ell_Loc bid' off') (v_VInt z1) in
Ok (env, m', rest, o_Nil)
end
| _, _, _ => fail ErrTypeMismatch
end
| bl_Runtime (rt_LoopGo var z1 z2 z3 body bl_Eps mu0) rest =>
let* loc0 := eval_lv fuel' g env mm (lv_Var var) in
let* loc := resolveLoc_fn mm loc0 in
match loc with
| ell_Loc bid' _ =>
let* m' := setMut_fn mm bid' mu0 in
Ok (env, m', bl_Stmt (s_Do var (expr_Val (v_VInt (Z.add z1 z3)))
(expr_Val (v_VInt z2)) (expr_Val (v_VInt z3)) body) rest, o_Nil)
end
| bl_Runtime (rt_LoopGo var z1 z2 z3 body (bl_Exit _) mu0) rest =>
let* loc0 := eval_lv fuel' g env mm (lv_Var var) in
let* loc := resolveLoc_fn mm loc0 in
match loc with
| ell_Loc bid' _ =>
let* m' := setMut_fn mm bid' mu0 in
Ok (env, m', rest, o_Nil)
end
| bl_Runtime (rt_LoopGo var z1 z2 z3 body (bl_Cycle _) mu0) rest =>
let* loc0 := eval_lv fuel' g env mm (lv_Var var) in
let* loc := resolveLoc_fn mm loc0 in
match loc with
| ell_Loc bid' _ =>
let* m' := setMut_fn mm bid' mu0 in
Ok (env, m', bl_Stmt (s_Do var (expr_Val (v_VInt (Z.add z1 z3)))
(expr_Val (v_VInt z2)) (expr_Val (v_VInt z3)) body) rest, o_Nil)
end
| bl_Runtime (rt_LoopGo var z1 z2 z3 body cur mu0) rest =>
let* r := step_bl fuel' g env mm cur in
match r with
| (env', m', cur', oc) =>
Ok (env', m', bl_Runtime (rt_LoopGo var z1 z2 z3 body cur' mu0) rest, oc)
end
| bl_Stmt (s_AllocateArray var bel) rest =>
let* bnds := evalBounds_fn fuel' bel g env mm in
let* loc0 := eval_lv fuel' g env mm (lv_Var var) in
match loc0 with
| ell_Loc bid off =>
let* ats := ofOption ErrUnbound (lookupAttrs_fn mm bid) in
if attrNotIn_fn attr_Allocatable ats then fail ErrAllocState
else let* st := load_fn mm (ell_Loc bid off) in
match st with
| v_VNull =>
let* ty := ofOption ErrUnbound (lookupTau_fn mm bid) in
match ty with
| tau_Alloc base =>
let* rk := ofOption ErrUnbound (lookupRank_fn mm bid) in
if Nat.ltb rk 1 then fail ErrAllocState
else
let '(m1, bnew) := alloc_fn mm kind_Heap bnds base in
let ats' := restrictTarget_fn ats in
let* m2 := setAttrs_fn m1 bnew ats' in
let* m' := store_fn m2 (ell_Loc bid off) (v_VRef bnew 0) in
Ok (env, m', rest, o_Nil)
| _ => fail ErrTypeMismatch
end
| _ => fail ErrAllocState
end
end
| bl_Stmt (s_AllocateScalar var) rest =>
let* loc0 := eval_lv fuel' g env mm (lv_Var var) in
match loc0 with
| ell_Loc bid off =>
let* ats := ofOption ErrUnbound (lookupAttrs_fn mm bid) in
if attrNotIn_fn attr_Allocatable ats then fail ErrAllocState
else let* st := load_fn mm (ell_Loc bid off) in
match st with
| v_VNull =>
let* ty := ofOption ErrUnbound (lookupTau_fn mm bid) in
match ty with
| tau_Alloc base =>
let* rk := ofOption ErrUnbound (lookupRank_fn mm bid) in
if negb (Nat.eqb rk 0) then fail ErrAllocState
else
let ats' := restrictTarget_fn ats in
let '(m1, bnew) := allocScalar_fn mm kind_Heap ats' (tau_Base base) mut_True in
let* m' := store_fn m1 (ell_Loc bid off) (v_VRef bnew 0) in
Ok (env, m', rest, o_Nil)
| _ => fail ErrTypeMismatch
end
| _ => fail ErrAllocState
end
end
| bl_Stmt (s_Deallocate var) rest =>
let* loc0 := eval_lv fuel' g env mm (lv_Var var) in
match loc0 with
| ell_Loc bid off =>
let* ats := ofOption ErrUnbound (lookupAttrs_fn mm bid) in
if attrNotIn_fn attr_Allocatable ats then fail ErrAllocState
else let* st := load_fn mm (ell_Loc bid off) in
match st with
| v_VRef b' _ =>
let* kd := ofOption ErrUnbound (lookupKind_fn mm b') in
match kd with
| kind_Heap =>
let* m1 := dealloc_fn mm b' in
let* m' := store_fn m1 (ell_Loc bid off) v_VNull in
Ok (env, m', rest, o_Nil)
| _ => fail ErrAllocState
end
| _ => fail ErrAllocState
end
end
| bl_Stmt (s_Call sub args) rest =>
let* fb := ofOption ErrUnbound (lookupSub_fn g sub) in
match fb with
| fbody_FBody pl dl body =>
let* bres := bindParams_fn fuel' g env mm pl args in
match bres with
| (Lpar, Lloc, sm, m0) =>
let* idres := initDecls_fn fuel' dl g Lpar m0 in
match idres with
| (L', m1) =>
let* rbody := run_bl fuel' g L' m1 body in
match rbody with
| (_, m2, oc) =>
let* m' := teardown_fn Lloc Lpar L' sm m2 in
Ok (env, m', rest, oc)
end
end
end
end
| bl_Stmt (s_FunCall lv fn args) rest =>
let* fdef := ofOption ErrUnbound (lookupFun_fn g fn) in
match fdef with
| (ty, fbody_FBody pl dl body) =>
let* bres := bindParams_fn fuel' g env mm pl args in
match bres with
| (Lpar, Lloc, sm, m0) =>
let* idres := initDecls_fn fuel' dl g Lpar m0 in
match idres with
| (L', m1) =>
let* floc := ofOption ErrUnbound (lookupL_fn L' fn) in
match floc with
| ell_Loc bf df =>
if negb (Nat.eqb df 0) then fail ErrNoRule
else let* ats := ofOption ErrUnbound (lookupAttrs_fn m1 bf) in
if orb (attrIn_fn attr_Pointer ats) (attrIn_fn attr_Allocatable ats)
then fail ErrNoRule
else let* tyf := ofOption ErrUnbound (lookupTau_fn m1 bf) in
if negb (tau_eqb tyf ty) then fail ErrTypeMismatch
else
let* loc0 := eval_lv fuel' g env m1 lv in
let* locd := resolveLoc_fn m1 loc0 in
match locd with
| ell_Loc bd _ =>
let* tyd := ofOption ErrUnbound (lookupTau_fn m1 bd) in
if negb (tau_eqb tyd ty) then fail ErrTypeMismatch
else
let* rbody := run_bl fuel' g L' m1 body in
match rbody with
| (_, m2, oc) =>
let* m3 := copyOut_fn m2 (ell_Loc bf 0) locd in
let* m' := teardown_fn Lloc Lpar L' sm m3 in
Ok (env, m', rest, oc)
end
end
end
end
end
end
end
end)
with run_bl (fuel : nat) (g : G) (env : L) (mm : M) (bb : bl) {struct fuel}
: res (L * M * o) :=
(match fuel with
| 0 => fail ErrFuel
| Datatypes.S fuel' =>
match bb with
| bl_Eps => Ok (env, mm, o_Nil)
| _ =>
match step_bl fuel' g env mm bb with
| Err e out => Err e out
| Ok (env', m', bb', o1) =>
match run_bl fuel' g env' m' bb' with
| Ok (env'', m'', o2) => Ok (env'', m'', oappend_fn o1 o2)
| Err e out => Err e (oappend_fn o1 out)
end
end
end
end).

Definition run_program (fuel : nat) (pr : PR) : res (M * o) :=
match pr with
| PR_Program (mainprog_Main _ body) =>
let '(dl, bb, gp) :=
match body with
| pbody_NoContains dl bb => (dl, bb, G_Empty)
| pbody_WithContains dl bb dfl => (dl, bb, buildProcs_fn dfl)
end in
let* id0 := initDecls_fn fuel dl gp L_Empty M_Empty in
match id0 with
| (env, m1) =>
let* r := run_bl fuel gp env m1 bb in
match r with
| (_, m', oc) => Ok (m', oc)
end
end
end.
