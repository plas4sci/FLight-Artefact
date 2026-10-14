(* Executable tests for the FLight reference interpreter.
There are few tests which asserts with expected term using eq_refl and few that computes term.
All tests builds flight state and runs it. *)

Require Import flightnew.
Require Import flightInterpreter.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Lists.List.
Import ListNotations.

Open Scope nat_scope.
(* below are some test wrappers to avoid repetitive computation *)


(* execution without wrapping it in a PR*)
Definition execFull (fuel : nat) (gp : G) (dl : decllist) (bb : bl)
: res (L * M * o) :=
let* id0 := initDecls_fn fuel dl gp L_Empty M_Empty in
match id0 with
| (env, m1) => run_bl fuel gp env m1 bb
end.

(* run the program and throw away trace when not needed for few tests*)
Definition exec (fuel : nat) (gp : G) (dl : decllist) (bb : bl)
: res (L * M) :=
let* r := execFull fuel gp dl bb in
match r with
| (env, mm, _) => Ok (env, mm)
end.

(* just the trace*)
Definition execOut (fuel : nat) (gp : G) (dl : decllist) (bb : bl)
: res o :=
let* r := execFull fuel gp dl bb in
match r with
| (_, _, oc) => Ok oc
end.

(* only error*)
Definition errOf {A : Type} (r : res A) : option err :=
match r with
| Err e _ => Some e
| Ok _ => None
end.

(* builds trace of ints for writes *)
Fixpoint traceZ (ks : list Z) : o :=
match ks with
| nil => o_Nil
| cons k rest => o_Cons (v_VInt k) (traceZ rest)
end.

(* asssertion for var reading *)
Definition readVar (st : res (L * M)) (var : x) : res v :=
let* r := st in
match r with
| (env, mm) =>
let* loc := ofOption ErrUnbound (lookupL_fn env var) in
let* loc' := resolveLoc_fn mm loc in
load_fn mm loc'
end.
(* array slot reading*)
Definition readSlot (st : res (L * M)) (var : x) (k : nat) : res v :=
let* r := st in
match r with
| (env, mm) =>
let* loc := ofOption ErrUnbound (lookupL_fn env var) in
let* loc' := resolveLoc_fn mm loc in
match loc' with
| ell_Loc bid off => load_fn mm (ell_Loc bid (off + k))
end
end.

Definition int_ (k : Z) : e := expr_Val (v_VInt k).
Definition var_ (var : x) : e := expr_LVal (lv_Var var).
Definition logi_ (b0 : bool) : e := expr_Val (v_VLogical b0).
Definition real_ (n0 : Z) (d : positive) : e := expr_Val (v_VReal (Qmake n0 d)).
Definition bin (op : op2) (a b : Z) : e := expr_BinOp (int_ a) op (int_ b).
Definition wvar (var : x) : s := s_Write (lv_Var var).

Definition INT : tau := tau_Base B_Int.
Definition REAL : tau := tau_Base B_Real.
Definition LOGI : tau := tau_Base B_Logical.
Definition noAttr : attrset := attrset_Nil.
Definition ptrAttr : attrset := attrset_Cons attr_Pointer attrset_Nil.
Definition allocAttr : attrset := attrset_Cons attr_Allocatable attrset_Nil.
Definition tgtAttr : attrset := attrset_Cons attr_Target attrset_Nil.
Definition paramAttr : attrset := attrset_Cons attr_Parameter attrset_Nil.

Definition idX : x := 1.
Definition idI : x := 2.
Definition idSum : x := 3.
Definition idA : x := 4.
Definition idC : x := 5.
Definition idK : x := 6.
Definition idR : x := 7.
Definition idP : x := 8.
Definition idT : x := 9.
Definition idQ : x := 10.
Definition idJ : x := 11.
Definition idY : x := 12.
Definition idB : x := 13.
Definition idIncr : p := 20.
Definition idDouble : f := 21.
Definition idPeek : p := 22.
Definition idSet : p := 23.
Definition idAdd1 : f := 24.

Definition cellX : cell :=
cell_Cell (meta_Meta kind_Static noAttr bpl_Nil INT 0 mut_True)
(mem_Bind mem_Empty 0 (v_VInt 42%Z)).

Definition stM : M := M_Bind M_Empty 2 cellX.
Definition stL : L := L_Bind L_Empty idX (ell_Loc 2 0).
Definition stG : G := G_Empty.

Definition ev (ex : e) : res v := eval_rv 100 stG stL stM ex.


(* 1. Expression evaluation   *)

Example t_load : load_fn stM (ell_Loc 2 0) = Ok (v_VInt 42%Z) := eq_refl.
Example t_load_missing : load_fn stM (ell_Loc 99 0) = Err ErrUnbound o_Nil := eq_refl.
Example t_lit : ev (int_ 7) = Ok (v_VInt 7%Z) := eq_refl.
Example t_lit0 : ev (int_ 0) = Ok (v_VInt 0%Z) := eq_refl.
Example t_lit_neg : ev (int_ (-3)) = Ok (v_VInt (-3)%Z) := eq_refl.
Example t_var : ev (var_ idX) = Ok (v_VInt 42%Z) := eq_refl.
Example t_neg : ev (expr_UnOp op1_Neg (var_ idX)) = Ok (v_VInt (-42)%Z) := eq_refl.
Example t_neg_lit : ev (expr_UnOp op1_Neg (int_ 8)) = Ok (v_VInt (-8)%Z) := eq_refl.
Example t_not : ev (expr_UnOp op1_Not (logi_ true)) = Ok (v_VLogical false) := eq_refl.
Example t_not_f : ev (expr_UnOp op1_Not (logi_ false)) = Ok (v_VLogical true) := eq_refl.
Example t_toint_id : ev (expr_UnOp op1_ToInt (int_ 9)) = Ok (v_VInt 9%Z) := eq_refl.
Example t_toreal : ev (expr_UnOp op1_ToReal (int_ 4)) = Ok (v_VReal (Qmake 4%Z 1%positive)) := eq_refl.
Example t_add : ev (expr_BinOp (var_ idX) op2_Add (int_ 3)) = Ok (v_VInt 45%Z) := eq_refl.
Example t_sub : ev (expr_BinOp (var_ idX) op2_Sub (int_ 2)) = Ok (v_VInt 40%Z) := eq_refl.
Example t_mul : ev (expr_BinOp (var_ idX) op2_Mul (int_ 2)) = Ok (v_VInt 84%Z) := eq_refl.
Example t_add_00 : ev (bin op2_Add 0 0) = Ok (v_VInt 0%Z) := eq_refl.
Example t_add_12 : ev (bin op2_Add 1 2) = Ok (v_VInt 3%Z) := eq_refl.
Example t_add_neg : ev (bin op2_Add (-4) 9) = Ok (v_VInt 5%Z) := eq_refl.
Example t_sub_10 : ev (bin op2_Sub 10 3) = Ok (v_VInt 7%Z) := eq_refl.
Example t_mul_66 : ev (bin op2_Mul 6 6) = Ok (v_VInt 36%Z) := eq_refl.
Example t_mul_neg : ev (bin op2_Mul (-3) 5) = Ok (v_VInt (-15)%Z) := eq_refl.
Example t_nested :
ev (expr_BinOp (expr_BinOp (var_ idX) op2_Add (int_ 3)) op2_Mul (int_ 2))
= Ok (v_VInt 90%Z) := eq_refl.
Example t_lt : ev (expr_BinOp (var_ idX) op2_Lt (int_ 100)) = Ok (v_VLogical true) := eq_refl.
Example t_le : ev (bin op2_Le 5 5) = Ok (v_VLogical true) := eq_refl.
Example t_gt : ev (bin op2_Gt 9 3) = Ok (v_VLogical true) := eq_refl.
Example t_ge : ev (bin op2_Ge 3 9) = Ok (v_VLogical false) := eq_refl.
Example t_eq : ev (bin op2_Eq 4 4) = Ok (v_VLogical true) := eq_refl.
Example t_neq : ev (bin op2_Neq 4 5) = Ok (v_VLogical true) := eq_refl.
Example t_eq_f : ev (bin op2_Eq 4 5) = Ok (v_VLogical false) := eq_refl.
Example t_and : ev (expr_BinOp (logi_ true) op2_And (logi_ false)) = Ok (v_VLogical false) := eq_refl.
Example t_or : ev (expr_BinOp (logi_ true) op2_Or (logi_ false)) = Ok (v_VLogical true) := eq_refl.
Example t_log_eq : ev (expr_BinOp (logi_ true) op2_Eq (logi_ true)) = Ok (v_VLogical true) := eq_refl.
Example t_div_zero : ev (expr_BinOp (var_ idX) op2_Div (int_ 0)) = Err ErrDivZero o_Nil := eq_refl.
Example t_div : ev (expr_BinOp (var_ idX) op2_Div (int_ 5)) = Ok (v_VInt 8%Z) := eq_refl.
Example t_div_exact : ev (bin op2_Div 15 5) = Ok (v_VInt 3%Z) := eq_refl.
Example t_div_trunc : ev (bin op2_Div 7 2) = Ok (v_VInt 3%Z) := eq_refl.
Example t_real_add :
ev (expr_BinOp (real_ 1%Z 2%positive) op2_Add (real_ 1%Z 2%positive))
= Ok (v_VReal (Qplus (Qmake 1%Z 2%positive) (Qmake 1%Z 2%positive))) := eq_refl.
Example t_type_mismatch_add :
ev (expr_BinOp (var_ idX) op2_Add (logi_ true)) = Err ErrTypeMismatch o_Nil := eq_refl.
Example t_int_trunc_neg :
ev (expr_UnOp op1_ToInt (real_ (-5)%Z 2%positive)) = Ok (v_VInt (-2)%Z) := eq_refl.
Example t_int_trunc_pos :
ev (expr_UnOp op1_ToInt (real_ 5%Z 2%positive)) = Ok (v_VInt 2%Z) := eq_refl.
Example t_unbound_var : ev (var_ idY) = Err ErrUnbound o_Nil := eq_refl.

Example t_store_roundtrip :
match store_fn stM (ell_Loc 2 0) (v_VInt 99%Z) with
| Err e out => Err e out
| Ok m' => load_fn m' (ell_Loc 2 0)
end = Ok (v_VInt 99%Z) := eq_refl.

Example t_freed_is_stuck :
match dealloc_fn stM 2 with
| Err e out => Err e out
| Ok m' => load_fn m' (ell_Loc 2 0)
end = Err ErrUseAfterFree o_Nil := eq_refl.

Definition cellConst : cell :=
cell_Cell (meta_Meta kind_Static paramAttr bpl_Nil INT 0 mut_True)
(mem_Bind mem_Empty 0 (v_VInt 42%Z)).

Example t_parameter_readonly :
store_fn (M_Bind M_Empty 2 cellConst) (ell_Loc 2 0) (v_VInt 1%Z)
= Err ErrWriteConstant o_Nil := eq_refl.

Definition cellLocked : cell :=
cell_Cell (meta_Meta kind_Static noAttr bpl_Nil INT 0 mut_False)
(mem_Bind mem_Empty 0 (v_VInt 42%Z)).

Example t_locked_readonly :
store_fn (M_Bind M_Empty 2 cellLocked) (ell_Loc 2 0) (v_VInt 1%Z)
= Err ErrWriteConstant o_Nil := eq_refl.


(* 2. Descriptor resolution   *)


Definition cellPtr : cell :=
cell_Cell (meta_Meta kind_Static ptrAttr bpl_Nil (tau_Ptr B_Int) 0 mut_True)
(mem_Bind mem_Empty 0 (v_VRef 2 0)).

Definition stMptr : M := M_Bind (M_Bind M_Empty 2 cellX) 5 cellPtr.

Example t_resolve_ptr : resolveLoc_fn stMptr (ell_Loc 5 0) = Ok (ell_Loc 2 0) := eq_refl.
Example t_resolve_direct : resolveLoc_fn stMptr (ell_Loc 2 0) = Ok (ell_Loc 2 0) := eq_refl.

Definition cellNullPtr : cell :=
cell_Cell (meta_Meta kind_Static ptrAttr bpl_Nil (tau_Ptr B_Int) 0 mut_True)
(mem_Bind mem_Empty 0 v_VNull).

Example t_resolve_null :
resolveLoc_fn (M_Bind M_Empty 5 cellNullPtr) (ell_Loc 5 0) = Err ErrNullDeref o_Nil := eq_refl.


(* 3. Column-major array layout  *)


Definition bnds2d : bpl :=
bpl_Cons (bp_Pair 1%Z 2%Z) (bpl_Cons (bp_Pair 1%Z 3%Z) bpl_Nil).

Definition subs (k1 k2 : Z) : vlist :=
vlist_Cons (v_VInt k1) (vlist_Cons (v_VInt k2) vlist_Nil).

Example t_layout_11 : arrayOffset bnds2d (subs 1 1) = Ok 0 := eq_refl.
Example t_layout_21 : arrayOffset bnds2d (subs 2 1) = Ok 1 := eq_refl.
Example t_layout_12 : arrayOffset bnds2d (subs 1 2) = Ok 2 := eq_refl.
Example t_layout_22 : arrayOffset bnds2d (subs 2 2) = Ok 3 := eq_refl.
Example t_layout_13 : arrayOffset bnds2d (subs 1 3) = Ok 4 := eq_refl.
Example t_layout_23 : arrayOffset bnds2d (subs 2 3) = Ok 5 := eq_refl.
Example t_size2d : bplSize_fn bnds2d = 6 := eq_refl.
Example t_size1d : bplSize_fn (bpl_Cons (bp_Pair 1%Z 3%Z) bpl_Nil) = 3 := eq_refl.
Example t_layout_oob_hi : arrayOffset bnds2d (subs 3 1) = Err ErrBounds o_Nil := eq_refl.
Example t_layout_oob_lo : arrayOffset bnds2d (subs 0 1) = Err ErrBounds o_Nil := eq_refl.
Example t_layout_rank :
arrayOffset bnds2d (vlist_Cons (v_VInt 1%Z) vlist_Nil) = Err ErrArity o_Nil := eq_refl.

(* 4. Counted loops   *)


Definition declsLoop : decllist :=
decllist_Cons (decl_Var INT noAttr osh_None idI)
(decllist_Cons (decl_WithParam INT noAttr osh_None idSum (int_ 0))
decllist_Nil).

Definition bodyLoop : bl :=
bl_Stmt (s_Assign (lv_Var idSum)
(expr_BinOp (var_ idSum) op2_Add (var_ idI))) bl_Eps.

Definition progLoop : bl :=
bl_Stmt (s_Do idI (int_ 1) (int_ 5) (int_ 1) bodyLoop) bl_Eps.

Definition runLoop := exec 4000 G_Empty declsLoop progLoop.

Example t_loop_sum : readVar runLoop idSum = Ok (v_VInt 15%Z) := eq_refl.
Example t_loop_index : readVar runLoop idI = Ok (v_VInt 6%Z) := eq_refl.

Definition progLoopEmpty : bl :=
bl_Stmt (s_Do idI (int_ 5) (int_ 1) (int_ 1) bodyLoop) bl_Eps.

Example t_loop_zero_trip :
readVar (exec 4000 G_Empty declsLoop progLoopEmpty) idSum = Ok (v_VInt 0%Z) := eq_refl.

Example t_loop_zero_stride :
errOf (exec 4000 G_Empty declsLoop
(bl_Stmt (s_Do idI (int_ 1) (int_ 5) (int_ 0) bodyLoop) bl_Eps))
= Some ErrZeroStride := eq_refl.

Example t_loop_one :
readVar (exec 4000 G_Empty declsLoop
(bl_Stmt (s_Do idI (int_ 7) (int_ 7) (int_ 1) bodyLoop) bl_Eps)) idSum
= Ok (v_VInt 7%Z) := eq_refl.

Example t_loop_two :
readVar (exec 4000 G_Empty declsLoop
(bl_Stmt (s_Do idI (int_ 1) (int_ 2) (int_ 1) bodyLoop) bl_Eps)) idSum
= Ok (v_VInt 3%Z) := eq_refl.

Definition bodyExit : bl :=
bl_Stmt (s_If (expr_BinOp (var_ idI) op2_Eq (int_ 3))
(bl_Exit bl_Eps) bl_Eps)
(bl_Stmt (s_Assign (lv_Var idSum)
(expr_BinOp (var_ idSum) op2_Add (var_ idI))) bl_Eps).

Example t_loop_exit :
readVar (exec 4000 G_Empty declsLoop
(bl_Stmt (s_Do idI (int_ 1) (int_ 5) (int_ 1) bodyExit) bl_Eps)) idSum
= Ok (v_VInt 3%Z) := eq_refl.

Definition bodyCycle : bl :=
bl_Stmt (s_If (expr_BinOp (var_ idI) op2_Eq (int_ 3))
(bl_Cycle bl_Eps) bl_Eps)
(bl_Stmt (s_Assign (lv_Var idSum)
(expr_BinOp (var_ idSum) op2_Add (var_ idI))) bl_Eps).

Example t_loop_cycle :
readVar (exec 4000 G_Empty declsLoop
(bl_Stmt (s_Do idI (int_ 1) (int_ 5) (int_ 1) bodyCycle) bl_Eps)) idSum
= Ok (v_VInt 12%Z) := eq_refl.

Definition declsNested : decllist :=
decllist_Cons (decl_Var INT noAttr osh_None idI)
(decllist_Cons (decl_Var INT noAttr osh_None idJ)
(decllist_Cons (decl_WithParam INT noAttr osh_None idSum (int_ 0))
decllist_Nil)).

Definition progNested : bl :=
bl_Stmt (s_Do idI (int_ 1) (int_ 2) (int_ 1)
(bl_Stmt (s_Do idJ (int_ 1) (int_ 3) (int_ 1) (bl_Exit bl_Eps))
(bl_Stmt (s_Assign (lv_Var idSum)
(expr_BinOp (var_ idSum) op2_Add (int_ 1))) bl_Eps)))
bl_Eps.

Example t_nested_exit_is_innermost :
readVar (exec 8000 G_Empty declsNested progNested) idSum
= Ok (v_VInt 2%Z) := eq_refl.

Definition progNestedCycle : bl :=
bl_Stmt (s_Do idI (int_ 1) (int_ 2) (int_ 1)
(bl_Stmt (s_Do idJ (int_ 1) (int_ 3) (int_ 1)
(bl_Stmt (s_Assign (lv_Var idSum)
(expr_BinOp (var_ idSum) op2_Add (int_ 1)))
(bl_Cycle bl_Eps)))
bl_Eps))
bl_Eps.

Example t_nested_cycle_is_innermost :
readVar (exec 8000 G_Empty declsNested progNestedCycle) idSum
= Ok (v_VInt 6%Z) := eq_refl.


(* 5. Explicit-shape arrays *)


Definition declsArr : decllist :=
decllist_Cons
(decl_Var (tau_Arr B_Int) noAttr
(osh_Explicit (bexprlist_Cons (bexpr_Pair (int_ 1) (int_ 3)) bexprlist_Nil))
idA)
(decllist_Cons (decl_Var INT noAttr osh_None idX) decllist_Nil).

Definition progArr : bl :=
bl_Stmt (s_ArrAssign idA
(elist_Cons (int_ 10) (elist_Cons (int_ 20) (elist_Cons (int_ 30) elist_Nil))))
(bl_Stmt (s_Assign (lv_Var idX)
(expr_LVal (lv_ArrAcc idA (elist_Cons (int_ 2) elist_Nil))))
bl_Eps).

Definition runArr := exec 4000 G_Empty declsArr progArr.

Example t_arr_read : readVar runArr idX = Ok (v_VInt 20%Z) := eq_refl.
Example t_arr_slot0 : readSlot runArr idA 0 = Ok (v_VInt 10%Z) := eq_refl.
Example t_arr_slot1 : readSlot runArr idA 1 = Ok (v_VInt 20%Z) := eq_refl.
Example t_arr_slot2 : readSlot runArr idA 2 = Ok (v_VInt 30%Z) := eq_refl.

Example t_arr_ctor_short :
errOf (exec 4000 G_Empty declsArr
(bl_Stmt (s_ArrAssign idA
(elist_Cons (int_ 10) (elist_Cons (int_ 20) elist_Nil))) bl_Eps))
= Some ErrArity := eq_refl.

Example t_arr_ctor_long :
errOf (exec 4000 G_Empty declsArr
(bl_Stmt (s_ArrAssign idA
(elist_Cons (int_ 10) (elist_Cons (int_ 20) (elist_Cons (int_ 30)
(elist_Cons (int_ 40) elist_Nil))))) bl_Eps))
= Some ErrArity := eq_refl.

Definition progArrOOB : bl :=
bl_Stmt (s_Assign (lv_Var idX)
(expr_LVal (lv_ArrAcc idA (elist_Cons (int_ 4) elist_Nil)))) bl_Eps.

Example t_arr_oob : errOf (exec 4000 G_Empty declsArr progArrOOB) = Some ErrBounds := eq_refl.

Example t_arr_oob_lo :
errOf (exec 4000 G_Empty declsArr
(bl_Stmt (s_Assign (lv_Var idX)
(expr_LVal (lv_ArrAcc idA (elist_Cons (int_ 0) elist_Nil)))) bl_Eps))
= Some ErrBounds := eq_refl.

Definition declsArr2 : decllist :=
decllist_Cons
(decl_Var (tau_Arr B_Int) noAttr
(osh_Explicit (bexprlist_Cons (bexpr_Pair (int_ 1) (int_ 2))
(bexprlist_Cons (bexpr_Pair (int_ 1) (int_ 2)) bexprlist_Nil)))
idA)
(decllist_Cons (decl_Var INT noAttr osh_None idX) decllist_Nil).

Definition progArr2 : bl :=
bl_Stmt (s_ArrAssign idA
(elist_Cons (int_ 1) (elist_Cons (int_ 2) (elist_Cons (int_ 3) (elist_Cons (int_ 4) elist_Nil)))))
(bl_Stmt (s_Assign (lv_Var idX)
(expr_LVal (lv_ArrAcc idA (elist_Cons (int_ 2) (elist_Cons (int_ 1) elist_Nil)))))
bl_Eps).

Example t_arr2_colmajor :
readVar (exec 4000 G_Empty declsArr2 progArr2) idX = Ok (v_VInt 2%Z) := eq_refl.


(* 6. Subroutines and functions                                        *)

Definition subIncr : D :=
D_SubDef idIncr (xlist_Cons idK xlist_Nil)
(fbody_FBody
(paramlist_Cons (param_Param m_InOut INT noAttr osh_None idK) paramlist_Nil)
decllist_Nil
(bl_Stmt (s_Assign (lv_Var idK)
(expr_BinOp (var_ idK) op2_Add (int_ 1))) bl_Eps)).

Definition gpIncr : G := buildProcs_fn (defnlist_Cons subIncr defnlist_Nil).

Definition declsC : decllist :=
decllist_Cons (decl_WithParam INT noAttr osh_None idC (int_ 5)) decllist_Nil.

Example t_sub_inout :
readVar (exec 4000 gpIncr declsC
(bl_Stmt (s_Call idIncr (elist_Cons (var_ idC) elist_Nil)) bl_Eps)) idC
= Ok (v_VInt 6%Z) := eq_refl.

Definition subPeek : D :=
D_SubDef idPeek (xlist_Cons idK xlist_Nil)
(fbody_FBody
(paramlist_Cons (param_Param m_In INT noAttr osh_None idK) paramlist_Nil)
decllist_Nil
(bl_Stmt (wvar idK) bl_Eps)).

Example t_sub_in_is_copy :
readVar (exec 4000 (buildProcs_fn (defnlist_Cons subPeek defnlist_Nil)) declsC
(bl_Stmt (s_Call idPeek (elist_Cons (var_ idC) elist_Nil)) bl_Eps)) idC
= Ok (v_VInt 5%Z) := eq_refl.

Example t_sub_in_write_trace :
execOut 4000 (buildProcs_fn (defnlist_Cons subPeek defnlist_Nil)) declsC
(bl_Stmt (s_Call idPeek (elist_Cons (var_ idC) elist_Nil)) bl_Eps)
= Ok (traceZ (5 :: nil)%Z) := eq_refl.

Definition subInAssign : D :=
D_SubDef idIncr (xlist_Cons idK xlist_Nil)
(fbody_FBody
(paramlist_Cons (param_Param m_In INT noAttr osh_None idK) paramlist_Nil)
decllist_Nil
(bl_Stmt (s_Assign (lv_Var idK)
(expr_BinOp (var_ idK) op2_Add (int_ 1))) bl_Eps)).

Example t_sub_in_is_locked :
errOf (exec 4000 (buildProcs_fn (defnlist_Cons subInAssign defnlist_Nil)) declsC
(bl_Stmt (s_Call idIncr (elist_Cons (var_ idC) elist_Nil)) bl_Eps))
= Some ErrWriteConstant := eq_refl.

Definition subOut : D :=
D_SubDef idSet (xlist_Cons idK xlist_Nil)
(fbody_FBody
(paramlist_Cons (param_Param m_Out INT noAttr osh_None idK) paramlist_Nil)
decllist_Nil
(bl_Stmt (s_Assign (lv_Var idK) (int_ 11)) bl_Eps)).

Example t_sub_out :
readVar (exec 4000 (buildProcs_fn (defnlist_Cons subOut defnlist_Nil)) declsC
(bl_Stmt (s_Call idSet (elist_Cons (var_ idC) elist_Nil)) bl_Eps)) idC
= Ok (v_VInt 11%Z) := eq_refl.

Example t_inout_needs_lvalue :
errOf (exec 4000 gpIncr declsC
(bl_Stmt (s_Call idIncr (elist_Cons (int_ 5) elist_Nil)) bl_Eps))
= Some ErrNoRule := eq_refl.

Example t_call_arity :
errOf (exec 4000 gpIncr declsC (bl_Stmt (s_Call idIncr elist_Nil) bl_Eps))
= Some ErrArity := eq_refl.

Definition funDouble : D :=
D_FunDef idDouble (xlist_Cons idK xlist_Nil) INT
(fbody_FBody
(paramlist_Cons (param_Param m_In INT noAttr osh_None idK) paramlist_Nil)
(decllist_Cons (decl_Var INT noAttr osh_None idDouble) decllist_Nil)
(bl_Stmt (s_Assign (lv_Var idDouble)
(expr_BinOp (var_ idK) op2_Mul (int_ 2))) bl_Eps)).

Definition gpDouble : G := buildProcs_fn (defnlist_Cons funDouble defnlist_Nil).

Definition declsR : decllist :=
decllist_Cons (decl_Var INT noAttr osh_None idR) decllist_Nil.

Example t_fun_scalar :
readVar (exec 4000 gpDouble declsR
(bl_Stmt (s_FunCall (lv_Var idR) idDouble
(elist_Cons (int_ 21) elist_Nil)) bl_Eps)) idR
= Ok (v_VInt 42%Z) := eq_refl.

Example t_fun_from_var :
readVar (exec 4000 gpDouble
(decllist_Cons (decl_WithParam INT noAttr osh_None idC (int_ 5))
(decllist_Cons (decl_Var INT noAttr osh_None idR) decllist_Nil))
(bl_Stmt (s_FunCall (lv_Var idR) idDouble
(elist_Cons (var_ idC) elist_Nil)) bl_Eps)) idR
= Ok (v_VInt 10%Z) := eq_refl.

(* 7. Allocatable scalars and arrays    *)


Definition declsAlloc : decllist :=
decllist_Cons (decl_Var (tau_Alloc B_Int) allocAttr osh_None idP) decllist_Nil.

Definition progAlloc : bl :=
bl_Stmt (s_AllocateScalar idP)
(bl_Stmt (s_Assign (lv_Var idP) (int_ 7)) bl_Eps).

Example t_alloc_scalar :
readVar (exec 4000 G_Empty declsAlloc progAlloc) idP = Ok (v_VInt 7%Z) := eq_refl.

Example t_use_before_allocate :
errOf (exec 4000 G_Empty declsAlloc
(bl_Stmt (s_Assign (lv_Var idP) (int_ 7)) bl_Eps)) = Some ErrNullDeref := eq_refl.

Example t_double_allocate :
errOf (exec 4000 G_Empty declsAlloc
(bl_Stmt (s_AllocateScalar idP) (bl_Stmt (s_AllocateScalar idP) bl_Eps)))
= Some ErrAllocState := eq_refl.

Example t_use_after_free :
errOf (exec 4000 G_Empty declsAlloc
(bl_Stmt (s_AllocateScalar idP)
(bl_Stmt (s_Assign (lv_Var idP) (int_ 7))
(bl_Stmt (s_Deallocate idP)
(bl_Stmt (wvar idP) bl_Eps)))))
= Some ErrNullDeref := eq_refl.

Definition declsAllocArr : decllist :=
decllist_Cons (decl_Var (tau_Alloc B_Int) allocAttr (osh_Deferred 1) idP)
(decllist_Cons (decl_Var INT noAttr osh_None idX) decllist_Nil).

Example t_alloc_arr_rank :
match initDecls_fn 100 declsAllocArr G_Empty L_Empty M_Empty with
| Ok (env, mm) =>
match lookupL_fn env idP with
| Some (ell_Loc bid _) => lookupRank_fn mm bid
| None => None
end
| Err _ _ => None
end = Some 1 := eq_refl.

Definition progAllocArr : bl :=
bl_Stmt (s_AllocateArray idP
(bexprlist_Cons (bexpr_Pair (int_ 1) (int_ 3)) bexprlist_Nil))
(bl_Stmt (s_ArrAssign idP
(elist_Cons (int_ 10) (elist_Cons (int_ 20) (elist_Cons (int_ 30) elist_Nil))))
(bl_Stmt (s_Assign (lv_Var idX)
(expr_LVal (lv_ArrAcc idP (elist_Cons (int_ 2) elist_Nil))))
bl_Eps)).

Definition runAllocArr := exec 4000 G_Empty declsAllocArr progAllocArr.

Example t_alloc_arr_read : readVar runAllocArr idX = Ok (v_VInt 20%Z) := eq_refl.
Example t_alloc_arr_slot2 : readSlot runAllocArr idP 2 = Ok (v_VInt 30%Z) := eq_refl.

Example t_alloc_arr_oob :
errOf (exec 4000 G_Empty declsAllocArr
(bl_Stmt (s_AllocateArray idP
(bexprlist_Cons (bexpr_Pair (int_ 1) (int_ 3)) bexprlist_Nil))
(bl_Stmt (s_Assign (lv_Var idX)
(expr_LVal (lv_ArrAcc idP (elist_Cons (int_ 4) elist_Nil))))
bl_Eps)))
= Some ErrBounds := eq_refl.

Example t_alloc_arr_wrong_form :
errOf (exec 4000 G_Empty declsAllocArr
(bl_Stmt (s_AllocateScalar idP) bl_Eps)) = Some ErrAllocState := eq_refl.


(* 8. Pointers and targets   *)

Definition declsPtr : decllist :=
decllist_Cons (decl_WithParam INT tgtAttr osh_None idT (int_ 5))
(decllist_Cons (decl_Var (tau_Ptr B_Int) ptrAttr osh_None idQ) decllist_Nil).

Definition progPtr : bl :=
bl_Stmt (s_PtrAssign (lv_Var idQ) (lv_Var idT))
(bl_Stmt (s_Assign (lv_Var idQ) (int_ 9)) bl_Eps).

Definition runPtr := exec 4000 G_Empty declsPtr progPtr.

Example t_ptr_alias : readVar runPtr idT = Ok (v_VInt 9%Z) := eq_refl.
Example t_ptr_deref : readVar runPtr idQ = Ok (v_VInt 9%Z) := eq_refl.

Example t_null_deref :
errOf (exec 4000 G_Empty declsPtr
(bl_Stmt (s_Assign (lv_Var idQ) (int_ 9)) bl_Eps)) = Some ErrNullDeref := eq_refl.

(*9. run_program, stray control, output *)


Definition wholeProgram : PR :=
PR_Program (mainprog_Main idX
(pbody_WithContains declsC
(bl_Stmt (s_Call idIncr (elist_Cons (var_ idC) elist_Nil)) bl_Eps)
(defnlist_Cons subIncr defnlist_Nil))).

Example t_run_program :
match run_program 4000 wholeProgram with
| Ok _ => true
| Err _ _ => false
end = true := eq_refl.

Example t_exit_top_level :
errOf (exec 4000 G_Empty declsLoop (bl_Exit bl_Eps)) = Some ErrStrayControl := eq_refl.

Example t_cycle_top_level :
errOf (exec 4000 G_Empty declsLoop (bl_Cycle bl_Eps)) = Some ErrStrayControl := eq_refl.

Example t_exit_via_branch :
errOf (exec 4000 G_Empty declsLoop
(bl_Stmt (s_If (expr_BinOp (int_ 1) op2_Eq (int_ 1))
(bl_Exit bl_Eps) bl_Eps) bl_Eps))
= Some ErrStrayControl := eq_refl.

Definition subExit : D :=
D_SubDef idIncr xlist_Nil
(fbody_FBody paramlist_Nil decllist_Nil (bl_Exit bl_Eps)).

Example t_exit_does_not_escape_a_call :
errOf (exec 4000 (buildProcs_fn (defnlist_Cons subExit defnlist_Nil)) declsLoop
(bl_Stmt (s_Do idI (int_ 1) (int_ 3) (int_ 1)
(bl_Stmt (s_Call idIncr elist_Nil) bl_Eps)) bl_Eps))
= Some ErrStrayControl := eq_refl.

Example t_no_output : execOut 4000 G_Empty declsLoop bl_Eps = Ok o_Nil := eq_refl.

Example t_write_one :
execOut 4000 G_Empty declsLoop (bl_Stmt (wvar idSum) bl_Eps)
= Ok (traceZ (0 :: nil)%Z) := eq_refl.

Example t_write_order :
execOut 4000 G_Empty declsLoop
(bl_Stmt (s_Assign (lv_Var idSum) (int_ 1))
(bl_Stmt (wvar idSum)
(bl_Stmt (s_Assign (lv_Var idSum) (int_ 2))
(bl_Stmt (wvar idSum) bl_Eps))))
= Ok (traceZ (1 :: 2 :: nil)%Z) := eq_refl.

Example t_write_is_pure :
readVar (exec 4000 G_Empty declsLoop (bl_Stmt (wvar idSum) bl_Eps)) idSum
= Ok (v_VInt 0%Z) := eq_refl.

Example t_write_loop_trajectory :
execOut 4000 G_Empty declsLoop
(bl_Stmt (s_Do idI (int_ 1) (int_ 3) (int_ 1)
(bl_Stmt (wvar idI) bl_Eps)) bl_Eps)
= Ok (traceZ (1 :: 2 :: 3 :: nil)%Z) := eq_refl.

Example t_write_loop_descending :
execOut 4000 G_Empty declsLoop
(bl_Stmt (s_Do idI (int_ 3) (int_ 1) (int_ (-1))
(bl_Stmt (wvar idI) bl_Eps)) bl_Eps)
= Ok (traceZ (3 :: 2 :: 1 :: nil)%Z) := eq_refl.

Example t_write_loop_exit :
execOut 4000 G_Empty declsLoop
(bl_Stmt (s_Do idI (int_ 1) (int_ 5) (int_ 1)
(bl_Stmt (s_If (expr_BinOp (var_ idI) op2_Eq (int_ 3))
(bl_Exit bl_Eps) bl_Eps)
(bl_Stmt (wvar idI) bl_Eps))) bl_Eps)
= Ok (traceZ (1 :: 2 :: nil)%Z) := eq_refl.

Example t_write_loop_cycle :
execOut 4000 G_Empty declsLoop
(bl_Stmt (s_Do idI (int_ 1) (int_ 4) (int_ 1)
(bl_Stmt (s_If (expr_BinOp (var_ idI) op2_Eq (int_ 2))
(bl_Cycle bl_Eps) bl_Eps)
(bl_Stmt (wvar idI) bl_Eps))) bl_Eps)
= Ok (traceZ (1 :: 3 :: 4 :: nil)%Z) := eq_refl.

Definition subWrite : D :=
D_SubDef idIncr (xlist_Cons idK xlist_Nil)
(fbody_FBody
(paramlist_Cons (param_Param m_In INT noAttr osh_None idK) paramlist_Nil)
decllist_Nil
(bl_Stmt (wvar idK) bl_Eps)).

Example t_write_from_callee :
execOut 4000 (buildProcs_fn (defnlist_Cons subWrite defnlist_Nil)) declsC
(bl_Stmt (wvar idC)
(bl_Stmt (s_Call idIncr (elist_Cons (int_ 7) elist_Nil))
(bl_Stmt (wvar idC) bl_Eps)))
= Ok (traceZ (5 :: 7 :: 5 :: nil)%Z) := eq_refl.

Example t_stuck_keeps_partial_trace :
execOut 4000 G_Empty declsLoop
(bl_Stmt (wvar idSum) (bl_Exit bl_Eps))
= Err ErrStrayControl (traceZ (0 :: nil)%Z) := eq_refl.

Example t_run_program_trace :
match run_program 4000
(PR_Program (mainprog_Main idX
(pbody_NoContains declsC (bl_Stmt (wvar idC) bl_Eps)))) with
| Ok (_, oc) => Ok oc
| Err e out => Err e out
end = Ok (traceZ (5 :: nil)%Z) := eq_refl.

(* 10. If, assignment, uninitialised, parameter decls    *)

Definition declsXY : decllist :=
decllist_Cons (decl_WithParam INT noAttr osh_None idX (int_ 1))
(decllist_Cons (decl_Var INT noAttr osh_None idY) decllist_Nil).

Example t_if_true :
readVar (exec 4000 G_Empty declsXY
(bl_Stmt (s_If (expr_BinOp (var_ idX) op2_Eq (int_ 1))
(bl_Stmt (s_Assign (lv_Var idY) (int_ 8)) bl_Eps)
(bl_Stmt (s_Assign (lv_Var idY) (int_ 9)) bl_Eps))
bl_Eps)) idY
= Ok (v_VInt 8%Z) := eq_refl.

Example t_if_false :
readVar (exec 4000 G_Empty declsXY
(bl_Stmt (s_If (expr_BinOp (var_ idX) op2_Eq (int_ 0))
(bl_Stmt (s_Assign (lv_Var idY) (int_ 8)) bl_Eps)
(bl_Stmt (s_Assign (lv_Var idY) (int_ 9)) bl_Eps))
bl_Eps)) idY
= Ok (v_VInt 9%Z) := eq_refl.

Example t_uninit_read :
errOf (exec 4000 G_Empty
(decllist_Cons (decl_Var INT noAttr osh_None idX) decllist_Nil)
(bl_Stmt (wvar idX) bl_Eps))
= Some ErrUninitialised := eq_refl.

Example t_assign_lit :
readVar (exec 4000 G_Empty
(decllist_Cons (decl_Var INT noAttr osh_None idX) decllist_Nil)
(bl_Stmt (s_Assign (lv_Var idX) (int_ 99)) bl_Eps)) idX
= Ok (v_VInt 99%Z) := eq_refl.

Example t_assign_add :
readVar (exec 4000 G_Empty
(decllist_Cons (decl_WithParam INT noAttr osh_None idX (int_ 10)) decllist_Nil)
(bl_Stmt (s_Assign (lv_Var idX)
(expr_BinOp (var_ idX) op2_Add (int_ 32))) bl_Eps)) idX
= Ok (v_VInt 42%Z) := eq_refl.

Definition declsParam : decllist :=
decllist_Cons (decl_WithParam INT paramAttr osh_None idX (int_ 3)) decllist_Nil.

Example t_param_read :
execOut 4000 G_Empty declsParam (bl_Stmt (wvar idX) bl_Eps)
= Ok (traceZ (3 :: nil)%Z) := eq_refl.

Example t_param_write :
errOf (exec 4000 G_Empty declsParam
(bl_Stmt (s_Assign (lv_Var idX) (int_ 1)) bl_Eps))
= Some ErrWriteConstant := eq_refl.

Example t_write_array :
execOut 4000 G_Empty declsArr
(bl_Stmt (s_ArrAssign idA
(elist_Cons (int_ 10) (elist_Cons (int_ 20) (elist_Cons (int_ 30) elist_Nil))))
(bl_Stmt (wvar idA) bl_Eps))
= Ok (traceZ (10 :: 20 :: 30 :: nil)%Z) := eq_refl.

Example t_logical_if :
readVar (exec 4000 G_Empty
(decllist_Cons (decl_WithParam LOGI noAttr osh_None idX (logi_ true))
(decllist_Cons (decl_Var INT noAttr osh_None idY) decllist_Nil))
(bl_Stmt (s_If (var_ idX)
(bl_Stmt (s_Assign (lv_Var idY) (int_ 1)) bl_Eps)
(bl_Stmt (s_Assign (lv_Var idY) (int_ 0)) bl_Eps)) bl_Eps)) idY
= Ok (v_VInt 1%Z) := eq_refl.

Example t_empty_main :
match run_program 100
(PR_Program (mainprog_Main idX (pbody_NoContains decllist_Nil bl_Eps))) with
| Ok (_, o_Nil) => true
| _ => false
end = true := eq_refl.

Example t_arr_elem_assign :
readVar (exec 4000 G_Empty declsArr
(bl_Stmt (s_ArrAssign idA
(elist_Cons (int_ 10) (elist_Cons (int_ 20) (elist_Cons (int_ 30) elist_Nil))))
(bl_Stmt (s_Assign (lv_ArrAcc idA (elist_Cons (int_ 1) elist_Nil)) (int_ 99))
(bl_Stmt (s_Assign (lv_Var idX)
(expr_LVal (lv_ArrAcc idA (elist_Cons (int_ 1) elist_Nil))))
bl_Eps)))) idX
= Ok (v_VInt 99%Z) := eq_refl.

(*  bind a run, then Compute prints the term. *)
Definition r_arr_oob_lo :=
errOf (exec 4000 G_Empty declsArr
(bl_Stmt (s_Assign (lv_Var idX)
(expr_LVal (lv_ArrAcc idA (elist_Cons (int_ 0) elist_Nil)))) bl_Eps)).

Compute r_arr_oob_lo.

Compute (ev (bin op2_Add 1 2)).
Compute (readVar runLoop idSum).
Compute (execOut 4000 G_Empty declsLoop (bl_Stmt (wvar idSum) bl_Eps)).

Compute (ev (expr_BinOp (var_ idX) op2_Div (int_ 0))).
Compute (ev (var_ idY)).
Compute (errOf (exec 4000 G_Empty declsLoop
(bl_Stmt (s_Do idI (int_ 1) (int_ 5) (int_ 0) bodyLoop) bl_Eps))).
Compute (errOf (exec 4000 G_Empty
(decllist_Cons (decl_Var INT noAttr osh_None idX) decllist_Nil)
(bl_Stmt (wvar idX) bl_Eps))).
Compute (errOf (exec 4000 G_Empty declsLoop (bl_Exit bl_Eps))).
Compute (errOf (exec 4000 G_Empty declsAlloc
(bl_Stmt (s_Assign (lv_Var idP) (int_ 7)) bl_Eps))).

(* Fuel 0 hits the base case of initDecls / run_bl before any statement. *)
Compute (errOf (exec 0 G_Empty declsLoop progLoop)).
(* small fuel *)
Compute (errOf (exec 5 G_Empty declsLoop progLoop)).

(* Full program, then run_program. Compute the trace only .

   program demo
     integer :: i
     integer :: s = 0
     do i = 1, 3
       s = s + i
       write(*,*) i
     end do
     write(*,*) s
   end program
*)
Definition demoDecls : decllist :=
decllist_Cons (decl_Var INT noAttr osh_None idI)
(decllist_Cons (decl_WithParam INT noAttr osh_None idSum (int_ 0))
decllist_Nil).

Definition demoBody : bl :=
bl_Stmt (s_Do idI (int_ 1) (int_ 3) (int_ 1)
(bl_Stmt (s_Assign (lv_Var idSum)
(expr_BinOp (var_ idSum) op2_Add (var_ idI)))
(bl_Stmt (wvar idI) bl_Eps)))
(bl_Stmt (wvar idSum) bl_Eps).

Definition demoProgram : PR :=
PR_Program (mainprog_Main idX (pbody_NoContains demoDecls demoBody)).

Definition programOut (pr : PR) : res o :=
match run_program 4000 pr with
| Ok (_, oc) => Ok oc
| Err e out => Err e out
end.

Compute (programOut demoProgram).

(* Negative full programs. Err still carries any writes done before the stuck step. *)

(* integer :: x
   write(*,*) x *)
Definition negUninit : PR :=
PR_Program (mainprog_Main idX
(pbody_NoContains
(decllist_Cons (decl_Var INT noAttr osh_None idX) decllist_Nil)
(bl_Stmt (wvar idX) bl_Eps))).

Compute (programOut negUninit).

(* integer :: x
   x = 10
   x = x / 0 *)
Definition negDiv0 : PR :=
PR_Program (mainprog_Main idX
(pbody_NoContains
(decllist_Cons (decl_Var INT noAttr osh_None idX) decllist_Nil)
(bl_Stmt (s_Assign (lv_Var idX) (int_ 10))
(bl_Stmt (s_Assign (lv_Var idX)
(expr_BinOp (var_ idX) op2_Div (int_ 0))) bl_Eps)))).

Compute (programOut negDiv0).

(* integer :: a(3), x
   a = [10, 20, 30]
   write(*,*) a(1)
   x = a(0) *)
Definition negOob : PR :=
PR_Program (mainprog_Main idX
(pbody_NoContains declsArr
(bl_Stmt (s_ArrAssign idA
(elist_Cons (int_ 10) (elist_Cons (int_ 20) (elist_Cons (int_ 30) elist_Nil))))
(bl_Stmt (s_Write (lv_ArrAcc idA (elist_Cons (int_ 1) elist_Nil)))
(bl_Stmt (s_Assign (lv_Var idX)
(expr_LVal (lv_ArrAcc idA (elist_Cons (int_ 0) elist_Nil)))) bl_Eps))))).

Compute (programOut negOob).

(* integer, parameter :: x = 3
   write(*,*) x
   x = 1 *)
Definition negParam : PR :=
PR_Program (mainprog_Main idX
(pbody_NoContains declsParam
(bl_Stmt (wvar idX)
(bl_Stmt (s_Assign (lv_Var idX) (int_ 1)) bl_Eps)))).

Compute (programOut negParam).

(* integer, allocatable :: p
   p = 7 *)
Definition negAlloc : PR :=
PR_Program (mainprog_Main idX
(pbody_NoContains declsAlloc
(bl_Stmt (s_Assign (lv_Var idP) (int_ 7)) bl_Eps))).

Compute (programOut negAlloc).

(* integer :: i
   exit *)
Definition negExit : PR :=
PR_Program (mainprog_Main idX
(pbody_NoContains
(decllist_Cons (decl_Var INT noAttr osh_None idI) decllist_Nil)
(bl_Exit bl_Eps))).

Compute (programOut negExit).

(* Well-formed programs that FLight still rejects.
   The first two are legal Fortran; FLight is stricter. *)

(* integer :: a(3)
   a = 1
   Fortran broadcasts the scalar; S-Assign needs a rank-0 name or an element. *)
Definition semBroadcast : PR :=
PR_Program (mainprog_Main idX
(pbody_NoContains declsArr
(bl_Stmt (s_Assign (lv_Var idA) (int_ 1)) bl_Eps))).

Compute (programOut semBroadcast).

(* integer :: a(3)
   a = [10, 20, 30]
   call foo(a+1)
 contains
   subroutine foo(x)
     integer, intent(in) :: x(:)
     write(*,*) x
   end
   Fortran may copy a temporary; FLight requires an l-value for an In array dummy. *)
Definition subArrIn : D :=
D_SubDef idPeek (xlist_Cons idK xlist_Nil)
(fbody_FBody
(paramlist_Cons (param_Param m_In (tau_Arr B_Int) noAttr (osh_Deferred 1) idK)
paramlist_Nil)
decllist_Nil
(bl_Stmt (wvar idK) bl_Eps)).

Definition semExprActual : PR :=
PR_Program (mainprog_Main idX
(pbody_WithContains declsArr
(bl_Stmt (s_ArrAssign idA
(elist_Cons (int_ 10) (elist_Cons (int_ 20) (elist_Cons (int_ 30) elist_Nil))))
(bl_Stmt (s_Call idPeek
(elist_Cons (expr_BinOp (var_ idA) op2_Add (int_ 1)) elist_Nil)) bl_Eps))
(defnlist_Cons subArrIn defnlist_Nil))).

Compute (programOut semExprActual).

(* integer :: t
   integer, pointer :: p
   t = 5
   p => t
  Fortran requires target or pointer on t. *)
Definition semNoTarget : PR :=
PR_Program (mainprog_Main idX
(pbody_NoContains
(decllist_Cons (decl_WithParam INT noAttr osh_None idT (int_ 5))
(decllist_Cons (decl_Var (tau_Ptr B_Int) ptrAttr osh_None idQ) decllist_Nil))
(bl_Stmt (s_PtrAssign (lv_Var idQ) (lv_Var idT)) bl_Eps))).

Compute (programOut semNoTarget).
