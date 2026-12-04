import CoreLean.WalkDirichletSharedBounds
import CoreLean.WalkScalarDirichletMixedChain
import CoreLean.WalkScalarDirichletCutoffSupport
import CoreLean.WalkScalarDirichletHolderEval
import CoreLean.WalkVectorDirichletSecondApproxL2
import CoreLean.PropagatorsCor

/-! Summing the scalar Dirichlet walk bounds at the compressed inverse. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse Filter Topology Transports
open scoped Matrix.Norms.L2Operator

private theorem norm_sum_chains_le {Q : Type*} [Fintype Q] {X : Type*}
    [NormedAddCommGroup X] (starts : Q → Prop) (meet : Q → Q → Prop) (n : ℕ)
    [DecidablePred starts] [DecidableRel meet]
    (term : Q → (Fin n → Q) → X) (K : ℝ)
    (hzero : ∀ q f, ¬ starts q → term q f = 0)
    (hbound : ∀ q f, starts q → List.IsChain meet (q :: List.ofFn f) → ‖term q f‖ ≤ K) :
    ‖∑ q : Q, ∑ f : Fin n → Q, if List.IsChain meet (q :: List.ofFn f) then term q f else 0‖ ≤
      (Fintype.card (Σ q : {q : Q // starts q},
        {f : Fin n → Q // List.IsChain meet (q.1 :: List.ofFn f)}) : ℝ) * K := by
  classical
  have hsum :
      (∑ q : Q, ∑ f : Fin n → Q, if List.IsChain meet (q :: List.ofFn f) then term q f else 0) =
      ∑ p : (Σ q : {q : Q // starts q},
        {f : Fin n → Q // List.IsChain meet (q.1 :: List.ofFn f)}), term p.1.1 p.2.1 := by
    rw [Fintype.sum_sigma]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := starts)]
    have hz : (∑ q ∈ Finset.univ.filter (fun q => ¬ starts q),
        ∑ f : Fin n → Q, if List.IsChain meet (q :: List.ofFn f) then term q f else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      simp only [hzero q _ hq', ite_self, Finset.sum_const_zero]
    rw [hz, add_zero, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  rw [hsum]
  calc
    _ ≤ ∑ p : (Σ q : {q : Q // starts q},
        {f : Fin n → Q // List.IsChain meet (q.1 :: List.ofFn f)}), ‖term p.1.1 p.2.1‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _p : (Σ q : {q : Q // starts q},
        {f : Fin n → Q // List.IsChain meet (q.1 :: List.ofFn f)}), K :=
      Finset.sum_le_sum fun p _ => hbound p.1.1 p.2.1 p.1.2 p.2.2
    _ = _ := by simp

private theorem norm_le_of_walk_levels {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {level : ℕ → X} {limit : X} (F : X →L[ℂ] Y)
    (hseries : SummableIn (normSeminorm ℂ X) level limit)
    {b K : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) (hK : 0 ≤ K)
    (hlevel : ∀ n, ‖F (level n)‖ ≤ 48 * b ^ n * K) : ‖F limit‖ ≤ 96 * K := by
  have hlim : Tendsto (fun n => ∑ m ∈ Finset.range n, level m) atTop (𝓝 limit) :=
    tendsto_iff_norm_sub_tendsto_zero.2 hseries.2
  have hlim' := (F.continuous.tendsto limit).comp hlim
  apply le_of_tendsto hlim'.norm
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply, map_sum]
  have hs : Summable (fun m : ℕ => 48 * b ^ m) :=
    (summable_geometric_of_lt_one hb (by linarith)).mul_left 48
  calc
    _ ≤ ∑ m ∈ Finset.range n, ‖F (level m)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range n, 48 * b ^ m * K :=
      Finset.sum_le_sum fun m _ => hlevel m
    _ = (∑ m ∈ Finset.range n, 48 * b ^ m) * K := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' m : ℕ, 48 * b ^ m) * K :=
      mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun _ _ => by positivity)) hK
    _ ≤ 96 * K := mul_le_mul_of_nonneg_right (PropagatorsCor.walk_sum_le hb hb') hK

private def reverseWalk {Q : Type*} (n : ℕ) : Equiv.Perm (Q × (Fin n → Q)) :=
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Q)
  let r : Equiv.Perm (Fin (n + 1) → Q) :=
    ⟨fun f i => f i.rev, fun f i => f i.rev,
      fun f => by funext i; simp only [Fin.rev_rev], fun f => by funext i; simp only [Fin.rev_rev]⟩
  e.trans (r.trans e.symm)

private theorem reverseWalk_apply {Q : Type*} {n : ℕ} (w : Q × (Fin n → Q)) (i : Fin (n + 1)) :
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Q)
    e (reverseWalk n w) i = e w i.rev := by
  simp only [reverseWalk, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem reverseWalk_reverse {Q : Type*} {n : ℕ} (w : Q × (Fin n → Q)) :
    reverseWalk n (reverseWalk n w) = w := by
  apply (Fin.consEquiv (fun _ : Fin (n + 1) => Q)).injective
  funext i
  rw [reverseWalk_apply, reverseWalk_apply, Fin.rev_rev]

private theorem reverseWalk_list {Q : Type*} {n : ℕ} (w : Q × (Fin n → Q)) :
    let v := reverseWalk n w
    v.1 :: List.ofFn v.2 = (w.1 :: List.ofFn w.2).reverse := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Q)
  have he (v : Q × (Fin n → Q)) : List.ofFn (e v) = v.1 :: List.ofFn v.2 := List.ofFn_cons _ _
  change _ :: List.ofFn _ = _
  rw [← he, ← he]
  have hr : e (reverseWalk n w) = fun i => e w i.rev := funext (reverseWalk_apply w)
  rw [hr]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_reverse]
    simp only [List.getElem_ofFn, List.length_ofFn]
    exact congrArg (e w) (Fin.ext (by simp [Fin.rev]))

private theorem lastCube_eq_getLast {Q : Type*} (q : Q) (l : List Q) :
    WalksG.lastCube q l = (q :: l).getLast (List.cons_ne_nil _ _) := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => exact ih a

private theorem reverseWalk_first {Q : Type*} {n : ℕ} (w : Q × (Fin n → Q)) :
    (reverseWalk n w).1 = WalksG.lastCube w.1 (List.ofFn w.2) := by
  rw [lastCube_eq_getLast]
  apply Option.some.inj
  have h := congrArg List.head? (reverseWalk_list w)
  simpa only [List.head?_cons, List.head?_reverse,
    List.getLast?_eq_some_getLast (List.cons_ne_nil w.1 (List.ofFn w.2))] using h

private theorem sum_reverse_walks {Q : Type*} [Fintype Q] {X : Type*} [AddCommMonoid X]
    (meet : Q → Q → Prop) [DecidableRel meet] (hsymm : ∀ ⦃q r⦄, meet q r → meet r q) (n : ℕ)
    (term : Q → (Fin n → Q) → X) :
    (∑ q : Q, ∑ l : Fin n → Q, if List.IsChain meet (q :: List.ofFn l) then term q l else 0) =
      ∑ q : Q, ∑ l : Fin n → Q, if List.IsChain meet (q :: List.ofFn l) then
        term (reverseWalk n (q, l)).1 (reverseWalk n (q, l)).2 else 0 := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let orig := fun w : Q × (Fin n → Q) =>
    if List.IsChain meet (w.1 :: List.ofFn w.2) then term w.1 w.2 else 0
  change (∑ w, orig w) = _
  rw [← Equiv.sum_comp (reverseWalk n) orig]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only [orig]
  congr 1
  rw [reverseWalk_list w, List.isChain_reverse]
  apply propext
  constructor <;> intro h
  · exact h.imp (by intro a b hab; exact hsymm hab)
  · exact h.imp (by intro a b hab; exact hsymm hab)

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "clm" => LinearMap.toContinuousLinearMap
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

open Classical in
private theorem norm_le_of_scalar_walk_sum
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {level : ℕ → Y} {limit : Y} (F : Y →L[ℂ] Z)
    (hseries : SummableIn (normSeminorm ℂ Y) level limit)
    (starts : Cube → Prop) [DecidablePred starts] (hStart : (Finset.univ.filter starts).card ≤ 48)
    {C_w K : ℝ} (hC_w : 0 ≤ C_w) (hK : 0 ≤ K)
    (hsize : 2 * (5 ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * C_w ≤ (S.L : ℝ) ^ S.mM)
    (term : ∀ n, Cube → (Fin n → Cube) → Z)
    (heq : ∀ n, F (level n) = ∑ q : Cube, ∑ l : Fin n → Cube,
      if List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: List.ofFn l)
        then term n q l else 0)
    (hzero : ∀ n q l, ¬ starts q → term n q l = 0)
    (hbd : ∀ n q l, ‖term n q l‖ ≤ (C_w / (S.L : ℝ) ^ S.mM) ^ n * K) : ‖F limit‖ ≤ 96 * K := by
  let M := (S.L : ℝ) ^ S.mM
  let J : ℝ := 5 ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4
  let step := C_w / M
  have hMpos : 0 < M := pow_pos (by exact_mod_cast S.Lpos) _
  have hJ : 0 ≤ J := by positivity
  have hstep : 0 ≤ step := div_nonneg hC_w hMpos.le
  have hsmall : J * step ≤ 1 / 2 := by
    change 2 * J * C_w ≤ M at hsize
    dsimp only [step]
    rw [← mul_div_assoc, div_le_iff₀ hMpos]
    linarith
  apply norm_le_of_walk_levels F hseries (mul_nonneg hJ hstep) hsmall hK
  intro n
  rw [heq]
  have hfinit := norm_sum_chains_le starts
    (scalarDirichletAdjacent hM hR hD) n (term n) (step ^ n * K)
    (hzero n) (fun q l _ _ => hbd n q l)
  refine hfinit.trans ?_
  let Chains := Σ q : {q : Cube // starts q},
    {l : Fin n → Cube // List.IsChain (scalarDirichletAdjacent hM hR hD) (q.1 :: List.ofFn l)}
  have hcast : (Fintype.card Chains : ℝ) ≤ 48 * J ^ n := by
    dsimp only [J]
    exact_mod_cast card_scalar_dirichlet_walks_with_starts_le hM hR hD starts hStart n
  calc
    _ ≤ (48 * J ^ n) * (step ^ n * K) :=
      mul_le_mul_of_nonneg_right hcast (mul_nonneg (pow_nonneg hstep _) hK)
    _ = 48 * (J * step) ^ n * K := by rw [mul_pow]; ring

omit [NeZero N] in
private theorem scalar_walk_output_zero (V : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) (y : Bp S) (f : Form) (hy : y ∉ ptsB hM hR q)
    {x : Fine} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD V q)
    let Δ := DeltaS S.toDomSeq V (Wf S V)
    let v := WalksG.walkTerm Δ H G q l f
    v x = 0 ∧ (∀ b κ, Dd b V κ v x = 0) ∧ Lap 1 V v x = 0 := by
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD V q)
  let Δ := DeltaS S.toDomSeq V (Wf S V)
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let E (q : Cube) := P * (WalksG.Kp Δ (H q) * G q * H q)
  let w := WalksG.walkTerm Δ H G q l f
  change w x = 0 ∧ (∀ b κ, Dd b V κ w x = 0) ∧ Lap 1 V w x = 0
  have hw : w = H q (G q (H q (WalksG.applyE (fun z v => E z v) l f))) :=
    scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD V q l f
  have hDd (b : Bool) (κ : Fin 4) : Dd b V κ w x = 0 := by
    rw [hw]
    exact derivative_cutoff_out hM hR hD V b κ q y hy _ hx
  refine ⟨?_, hDd, ?_⟩
  · rw [hw]
    change (hWDir S hM hR hD q x : ℂ) • (G q (H q (WalksG.applyE (fun z v => E z v) l f))) x = 0
    have hcut : hWDir S hM hR hD q x = 0 := by
      by_contra h
      have hQ := bc_mem_ptsQ_of_near hM hR (q := q) (z := x)
        (by rw [dinf_self'' S]; omega) (dir_cutoff_ne_zero hM hR hD h)
      rw [bc_of_mem_blk S.toDomSeq y.2 hx] at hQ
      exact hy ((mem_ptsB hM hR).mpr hQ)
    simp [hcut]
  · rw [lap_one_eq_signed V w x]
    rw [Finset.sum_eq_zero (fun κ _ => by rw [hDd true κ, hDd false κ, add_zero]), neg_zero]

omit [NeZero N] in
private theorem clm_end_pow (A : Op) (n : ℕ) : clm (A ^ n) = clm A ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    rfl

open Classical in
set_option maxHeartbeats 1700000 in
-- The walk-level equality is stated for linear endomorphisms before conversion to continuous maps.
private theorem norm_le_of_scalar_forward_walks
    {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {δ B_sf C_w K : ℝ} (hC_w : 0 ≤ C_w) (hK : 0 ≤ K)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (starts : Cube → Prop) [DecidablePred starts] (hStart : (Finset.univ.filter starts).card ≤ 48)
    (f : Form) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (T : Form →ₗ[ℂ] Z) :
    let H := hCDir (N := N) S hM hR hD
    let C := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD V q)
    let Δ := DeltaS S.toDomSeq V (Wf S V)
    let v := fun q l => WalksG.walkTerm Δ H C q l f
    (∀ q l, ¬ starts q → T (v q l) = 0) →
      (∀ q l, ‖T (v q l)‖ ≤ (C_w / (S.L : ℝ) ^ S.mM) ^ l.length * K) →
      ‖T (cinv (piD (S.ef ⁻¹' ΩD)) Δ f)‖ ≤ 96 * K := by
  classical
  intro H C Δ v hzero hbd
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let R := P * WalksG.Rp Δ H C * P
  let level (n : ℕ) := clm (WalksG.G0 H C) * clm R ^ n
  let inv := cinv P Δ
  let F : (Form →L[ℂ] Form) →L[ℂ] Z := (clm T).comp (ContinuousLinearMap.apply ℂ Form f)
  let term (n : ℕ) (q : Cube) (l : Fin n → Cube) := T (v q (List.ofFn l))
  have hsum : SummableIn (normSeminorm ℂ (Form →L[ℂ] Form)) level (clm inv) :=
    hseries.2.2.2.2.1 _
  have hsize : 2 * (5 ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * C_w ≤ (S.L : ℝ) ^ S.mM :=
    hseries.1
  change ‖F (clm inv)‖ ≤ _
  apply norm_le_of_scalar_walk_sum hM hR hD (Y := Form →L[ℂ] Form) (Z := Z)
    (level := level) (limit := clm inv) F hsum starts hStart (C_w := C_w) hC_w hK hsize term
  · intro n
    have heq : level n = clm (WalksG.G0 H C * R ^ n) := by
      dsimp [level]
      rw [← clm_end_pow]
      rfl
    let eval : Op →ₗ[ℂ] Z := T.comp (LinearMap.applyₗ f)
    have hF (W : Op) : F (clm W) = eval W := rfl
    rw [heq, hF, scalar_dirichlet_walk_level hM hR hme heM hD V hM₃ n, map_sum]
    simp only [map_sum, apply_ite, map_zero]
    rfl
  · intro n q l hy
    exact hzero q (List.ofFn l) hy
  · intro n q l
    simpa only [List.length_ofFn] using hbd q (List.ofFn l)

set_option maxHeartbeats 4600000 in
-- The continuous inverse and the walk levels use several finite-dimensional operator types.
/-- Summing the retained scalar walks gives the value, signed output
difference and Laplacian bounds of the compressed scalar inverse. -/
theorem retained_scalar_inverse_plain_pointwise
    {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {δ B_sf B C_w : ℝ} (hC_w : 0 ≤ C_w)
    (hB_sf : 0 ≤ B_sf) (hB : 0 ≤ B)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hpoint : ScalarWalkPlainPointwiseClaims hM hR hme heM hD V C_w B_sf B (δ / 2))
    (y p : Bp S) (f : Form) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f x = 0)
    (hfA : ∀ x, ‖f x‖ ≤ A) :
    let v := cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V)) f
    let P := Real.exp (-(δ / 2 * dB S y p)) * A
    nrmB S v y ≤ 96 * B_sf * aB S y ^ (2 : ℕ) * P ∧
      (∀ b κ, nrmB S (Dd b V κ v) y ≤ 96 * B * aB S y * P) ∧
      nrmB S (Lap 1 V v) y ≤ 96 * B * P := by
  classical
  let H := hCDir (N := N) S hM hR hD
  let C := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD V q)
  let Δ := DeltaS S.toDomSeq V (Wf S V)
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let inv := cinv P Δ
  let step := C_w / (S.L : ℝ) ^ S.mM
  let weight := Real.exp (-(δ / 2 * dB S y p)) * A
  have hweight : 0 ≤ weight := mul_nonneg (Real.exp_pos _).le hA
  have ha : 0 ≤ aB S y := (aB_pos S y).le
  have hdist : 0 ≤ dB S y p := S.dF_nonneg y.1 p.1
  have hterm (q : Cube) (l : List Cube) (b : Bool) (κ : Fin 4) :=
    (hpoint q l y p b κ f hA hf hfA (dB S y p) hdist).1
      (WalksG.isLow_endpoint_distance (ptsB hM hR) (dB S)
        (fun y z w => S.dF_triangle y.1 z.1 w.1) l y p)
  have happly (T : Op) (K : ℝ) (hK : 0 ≤ K)
      (x : Fine)
      (hzero : ∀ q l, y ∉ ptsB hM hR q → T (WalksG.walkTerm Δ H C q l f) x = 0)
      (hbd : ∀ q l, ‖T (WalksG.walkTerm Δ H C q l f) x‖ ≤ step ^ l.length * K) :
      ‖T (inv f) x‖ ≤ 96 * K := by
    exact norm_le_of_scalar_forward_walks hM hR hme heM hD hG V hM₃ hC_w hK hseries
      (fun q => y ∈ ptsB2 hM hR q) (card_ptsB2_le hM hR hM₃ y) f
      ((LinearMap.proj x : Form →ₗ[ℂ] Mat).comp T)
      (fun q l hy => hzero q l (fun hy' => hy (ptsB_sub_ptsB2 hM hR q hy'))) hbd
  change nrmB S (inv f) y ≤ 96 * B_sf * aB S y ^ (2 : ℕ) * weight ∧
    (∀ b κ, nrmB S (Dd b V κ (inv f)) y ≤ 96 * B * aB S y * weight) ∧
    nrmB S (Lap 1 V (inv f)) y ≤ 96 * B * weight
  refine ⟨?_, fun b κ => ?_, ?_⟩
  · apply nrmB_le_of (by positivity)
    intro x hx
    have hu := happly 1 (B_sf * aB S y ^ (2 : ℕ) * weight) (by positivity) x
      (fun q l hy => (scalar_walk_output_zero hM hR hme heM hD V q l y f hy hx).1)
      (fun q l => by
        have h := (norm_le_nrmB (WalksG.walkTerm Δ H C q l f) y hx).trans (hterm q l true 0).1
        convert h using 1
        dsimp only [step, weight]
        ring)
    simpa only [one_apply_eq_self, mul_assoc] using hu
  · apply nrmB_le_of (by positivity)
    intro x hx
    have hu := happly (DdL b V κ) (B * aB S y * weight) (by positivity) x
      (fun q l hy => (scalar_walk_output_zero hM hR hme heM hD V q l y f hy hx).2.1 b κ)
      (fun q l => by
        have h := (norm_le_nrmB (Dd b V κ (WalksG.walkTerm Δ H C q l f)) y hx).trans
          (hterm q l b κ).2.1
        convert h using 1
        · rfl
        · dsimp only [step, weight]
          ring)
    simpa only [DdL_apply, mul_assoc] using hu
  · apply nrmB_le_of (by positivity)
    intro x hx
    have hu := happly (LapL S V) (B * weight) (by positivity) x
      (fun q l hy => (LapL_apply S V _ _).trans
        (scalar_walk_output_zero hM hR hme heM hD V q l y f hy hx).2.2)
      (fun q l => by
        have h := (norm_le_nrmB (Lap 1 V (WalksG.walkTerm Δ H C q l f)) y hx).trans
          (hterm q l true 0).2.2
        rw [LapL_apply]
        convert h using 1
        dsimp only [step, weight]
        ring)
    simpa only [LapL_apply, mul_assoc] using hu

open Classical in
set_option maxHeartbeats 1500000 in
-- Reverse the finite levels before using the count at the output block.
private theorem norm_le_of_scalar_transposed_walks
    {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    {δ B_sf C_w K : ℝ} (hC_w : 0 ≤ C_w) (hK : 0 ≤ K)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (starts : Cube → Prop) [DecidablePred starts] (hStart : (Finset.univ.filter starts).card ≤ 48)
    (f : Form) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (T : Form →ₗ[ℂ] Z)
    (hzero : ∀ q l, ¬ starts (WalksG.lastCube q l) →
      T (scalarDirichletWalkT hM hR hme heM hD V q l f) = 0)
    (hbd : ∀ q l, ‖T (scalarDirichletWalkT hM hR hme heM hD V q l f)‖ ≤
      (C_w / (S.L : ℝ) ^ S.mM) ^ l.length * K) :
    ‖T (cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V)) f)‖ ≤ 96 * K := by
  classical
  obtain ⟨hsize, _, _, _, _, _, _, _, _, _, _, htranspose, _⟩ := hseries
  let inv := cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V))
  let tr (q : Cube) (l : List Cube) := scalarDirichletWalkTLinear hM hR hme heM hD V q l
  let meet := scalarDirichletAdjacent hM hR hD
  let level (n : ℕ) := clm (∑ q : Cube, ∑ l : Fin n → Cube,
    if List.IsChain meet (q :: List.ofFn l) then tr q (List.ofFn l) else 0)
  have hsum : SummableIn (normSeminorm ℂ (Form →L[ℂ] Form)) level (clm inv) := htranspose.2 _
  have hs : ∀ ⦃q r⦄, meet q r → meet r q := by
    rintro q r ⟨hq, hr, z, hzq, hzr⟩
    exact ⟨hr, hq, z, hzr, hzq⟩
  let F : (Form →L[ℂ] Form) →L[ℂ] Z := (clm T).comp (ContinuousLinearMap.apply ℂ Form f)
  change ‖F (clm inv)‖ ≤ _
  let term (n : ℕ) (q : Cube) (l : Fin n → Cube) :=
    let w := reverseWalk n (q, l)
    T (tr w.1 (List.ofFn w.2) f)
  apply norm_le_of_scalar_walk_sum hM hR hD (Y := Form →L[ℂ] Form) (Z := Z)
    (level := level) (limit := clm inv) F hsum starts hStart (C_w := C_w) hC_w hK hsize term
  · intro n
    let eval : Op →ₗ[ℂ] Z := T.comp (LinearMap.applyₗ f)
    have hF (W : Op) : F (clm W) = eval W := rfl
    change F (clm _) = _
    simp only [hF, map_sum, apply_ite, map_zero]
    exact sum_reverse_walks meet hs n (fun q l => T (tr q (List.ofFn l) f))
  · intro n q l hy
    let w := reverseWalk n (q, l)
    have hlast : WalksG.lastCube w.1 (List.ofFn w.2) = q := by
      rw [← reverseWalk_first w, show reverseWalk n w = (q, l) from reverseWalk_reverse (q, l)]
    change T (scalarDirichletWalkTLinear hM hR hme heM hD V w.1 (List.ofFn w.2) f) = 0
    rw [scalar_dirichlet_walkT_linear_apply]
    exact hzero w.1 (List.ofFn w.2) (hlast.symm ▸ hy)
  · intro n q l
    let w := reverseWalk n (q, l)
    change ‖T (scalarDirichletWalkTLinear hM hR hme heM hD V w.1 (List.ofFn w.2) f)‖ ≤ _
    rw [scalar_dirichlet_walkT_linear_apply]
    simpa only [List.length_ofFn] using hbd w.1 (List.ofFn w.2)

set_option maxHeartbeats 1500000 in
-- The end cutoff controls the source-differentiated transposed terms.
/-- The signed source difference of the compressed scalar inverse is bounded
by summing the transposed levels, counted from the last cube. -/
theorem retained_scalar_inverse_source_difference
    {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {δ B_sf B C_w : ℝ} (hC_w : 0 ≤ C_w) (hB : 0 ≤ B)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hpoint : ScalarWalkPlainPointwiseClaims hM hR hme heM hD V C_w B_sf B (δ / 2))
    (y p : Bp S) (b : Bool) (κ : Fin 4) (f : Form) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f x = 0)
    (hfA : ∀ x, ‖f x‖ ≤ A) :
    nrmB S (cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V)) (Dd b V κ f)) y ≤
      96 * B * aB S y * (Real.exp (-(δ / 2 * dB S y p)) * A) := by
  let g := Dd b V κ f
  let K := B * aB S y * (Real.exp (-(δ / 2 * dB S y p)) * A)
  have hK : 0 ≤ K := by
    have ha := (aB_pos S y).le
    dsimp only [K]
    positivity
  rw [show 96 * B * aB S y * (Real.exp (-(δ / 2 * dB S y p)) * A) = 96 * K by dsimp [K]; ring]
  apply nrmB_le_of (by positivity)
  intro x hx
  let T : Form →ₗ[ℂ] Mat := LinearMap.proj x
  change ‖T (cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V)) g)‖ ≤ _
  apply norm_le_of_scalar_transposed_walks hM hR hme heM hD hG V hC_w hK hseries
    (fun q => y ∈ ptsB2 hM hR q) (card_ptsB2_le hM hR hM₃ y) g T
  · intro q l hy
    change scalarDirichletWalkT hM hR hme heM hD V q l g x = 0
    apply scalar_dirichlet_transpose_zero_of_output hM hR hme heM hD V
    left
    exact cutoff_zero_off_stencil hM hR hD (WalksG.lastCube q l) y
      (fun hy' => hy (ptsB_sub_ptsB2 hM hR (WalksG.lastCube q l) hy')) hx
      (by rw [dinf_self'' S]; omega)
  · intro q l
    have hdist : 0 ≤ dB S y p := S.dF_nonneg y.1 p.1
    have hbound := (hpoint q l y p b κ f hA hf hfA (dB S y p) hdist).2
      (WalksG.isLow_endpoint_distance (ptsB hM hR) (dB S)
        (fun y z w => S.dF_triangle y.1 z.1 w.1) (q :: l).reverse.tail y p)
    have h := (norm_le_nrmB (scalarDirichletWalkT hM hR hme heM hD V q l g) y hx).trans hbound
    exact h.trans_eq (by dsimp only [K]; ring)

set_option maxHeartbeats 1500000 in
-- The mixed term passes through the linear evaluation of the signed output difference.
/-- The mixed source and output differences of the compressed scalar inverse
satisfy the summed pointwise Hölder-source estimate. -/
theorem retained_scalar_inverse_mixed_pointwise
    {G : GaugeGroup N} (hG : G.LieInput) (U₀ V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {δ B_sf C_w C η : ℝ} (hC_w : 0 ≤ C_w) (hC : 0 ≤ C)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hpoint : ScalarWalkMixedPointwiseClaims hM hR hme heM hD U₀ V η C_w C (δ / 2) 1)
    (y p : Bp S) (s t : Bool) (κ ν : Fin 4) (f : Form) {γ A B : ℝ}
    (hγ : η ≤ γ) (hγ₁ : γ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) (hfA : ∀ x, ‖f x‖ ≤ A)
    (hfB : Transports.holderNorm S.L (S.toDomSeq.sc p.1) U₀ γ (fun (_ : Unit) => f) ≤ B) :
    let G' := cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V))
    nrmB S (Dd s V κ (G' (Dd t V ν f))) y ≤
      96 * C * Real.exp (-(δ / 2 * dB S y p)) * (B + A) := by
  intro G'
  let H := hCDir (N := N) S hM hR hD
  let Cq := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD V q)
  let Δ := DeltaS S.toDomSeq V (Wf S V)
  let g := Dd t V ν f
  let w := Real.exp (-(δ / 2 * dB S y p))
  let K := C * w * (B + A)
  have hK : 0 ≤ K := by dsimp only [K, w]; positivity
  have hcoef : 96 * C * w * (B + A) = 96 * K := by dsimp only [K]; ring
  change nrmB S (Dd s V κ (G' g)) y ≤ 96 * C * w * (B + A)
  rw [hcoef]
  apply nrmB_le_of (mul_nonneg (by norm_num) hK)
  intro x hx
  let T : Form →ₗ[ℂ] Mat := (LinearMap.proj x : Form →ₗ[ℂ] Mat).comp (DdL s V κ)
  change ‖T (G' g)‖ ≤ _
  apply norm_le_of_scalar_forward_walks hM hR hme heM hD hG V hM₃ hC_w hK hseries
    (fun q => y ∈ ptsB2 hM hR q) (card_ptsB2_le hM hR hM₃ y) g T
  · intro q l hy
    exact (scalar_walk_output_zero hM hR hme heM hD V q l y g
      (fun hy' => hy (ptsB_sub_ptsB2 hM hR q hy')) hx).2.1 s κ
  · intro q l
    let v := WalksG.walkTerm Δ H Cq q l g
    have hdist : 0 ≤ dB S y p := S.dF_nonneg y.1 p.1
    have hlen := WalksG.isLow_endpoint_distance (ptsB hM hR) (dB S)
      (fun y z w => S.dF_triangle y.1 z.1 w.1) l y p
    have h := hpoint s κ t ν q l y p f γ hγ hγ₁ hA hB hf hfA hfB (dB S y p) hdist hlen
    change ‖Dd s V κ v x‖ ≤ _
    refine ((norm_le_nrmB (Dd s V κ v) y hx).trans h).trans_eq ?_
    rw [one_mul]
    dsimp only [K, w]
    ring

local notation "BlockSites[" y "]" => {x : Fine // x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1}

private noncomputable def blockL2Eval (y : Bp S) :
    Form →ₗ[ℂ] EuclideanSpace ℂ (BlockSites[y] × (Fin N × Fin N)) :=
  let c : ℂ := (Real.sqrt ((N : ℝ)⁻¹) : ℂ)
  (WithLp.linearEquiv 2 ℂ ((BlockSites[y] × (Fin N × Fin N)) → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun i =>
      { toFun := fun v => c * v i.1.1 i.2.2 i.2.1
        map_add' := fun u v => mul_add c (u i.1.1 i.2.2 i.2.1) (v i.1.1 i.2.2 i.2.1)
        map_smul' := fun a v => mul_left_comm c a (v i.1.1 i.2.2 i.2.1) })

omit [NeZero N] in
set_option maxHeartbeats 1400000 in
-- The Euclidean norm unfolds through the matrix and block index types.
private theorem norm_blockL2Eval (y : Bp S) (f : Form) : ‖blockL2Eval y f‖ = nrm2 S f y := by
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (∑ i : BlockSites[y] × (Fin N × Fin N),
      ‖(Real.sqrt ((N : ℝ)⁻¹) : ℂ) * f i.1.1 i.2.2 i.2.1‖ ^ 2) = _
  unfold nrm2
  congr 1
  have hn : 0 ≤ (N : ℝ)⁻¹ := by positivity
  simp only [Fintype.sum_prod_type, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hn]
  calc
    _ = ∑ x : BlockSites[y], hs2 (f x.1) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hs2_eq_sum, Finset.mul_sum]
      simp only [Complex.normSq_eq_norm_sq, Finset.mul_sum]
    _ = _ := (Finset.sum_subtype (p := fun x => x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1)
      (Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) (fun _ => Iff.rfl) (fun x => hs2 (f x))).symm

omit [NeZero N] in
theorem nrm2_sum_le {ι : Type*} [Fintype ι] (y : Bp S) (f : ι → Form) :
    nrm2 S (∑ ν, f ν) y ≤ ∑ ν, nrm2 S (f ν) y := by
  simp_rw [← norm_blockL2Eval, map_sum]
  exact norm_sum_le _ _

omit [NeZero N] in
private theorem blockL2Eval_zero (y : Bp S) (f : Form)
    (hf : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, f x = 0) : blockL2Eval y f = 0 :=
  norm_eq_zero.mp ((norm_blockL2Eval y f).trans (nrm2_eq_zero S f y hf))

omit [NeZero N] in
private theorem scalar_walk_second_output_zero (V : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) (y : Bp S) (f : Form) (hy : y ∉ ptsB2 hM hR q)
    (s t : Bool) (κ ν : Fin 4) {x : Fine} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    let H := hCDir (N := N) S hM hR hD
    let C := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD V q)
    let Δ := DeltaS S.toDomSeq V (Wf S V)
    Dd s V κ (Dd t V ν (WalksG.walkTerm Δ H C q l f)) x = 0 := by
  intro H C Δ
  rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD V]
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let E (r : Cube) := P * (WalksG.Kp Δ (H r) * C r * H r)
  let v := C q (H q (WalksG.applyE (fun r a => E r a) l f))
  change Dd s V κ (Dd t V ν (H q v)) x = 0
  have hz (z : Fine) (hzx : Blocks.dinf z x ≤ 2) : H q v z = 0 := by
    have hcut : hWDir S hM hR hD q z = 0 := by
      by_contra h
      exact dir_cutoff_ne_zero hM hR hD h (hW_zero_of_not_ptsB2 hM hR q hy hx hzx)
    change (hWDir S hM hR hD q z : ℂ) • v z = 0
    rw [hcut, Complex.ofReal_zero, zero_smul]
  have hd (z : Fine) (hzx : Blocks.dinf z x ≤ 1) : Dd t V ν (H q v) z = 0 := by
    have h₂ : Blocks.dinf (z + sh t ν) x ≤ 2 :=
      (Blocks.dinf_triangle _ z x).trans (by have hd := dinf_sh_le t ν z; omega)
    rw [Dd_congr_at t V ν (l' := 0) (hz z (hzx.trans (by norm_num))) (hz _ h₂)]
    cases t <;> simp [Dd, Dfw, Dbw, Ad]
  rw [Dd_congr_at s V κ (l' := 0) (hd x (by rw [dinf_self'' S]; omega)) (hd _ (dinf_sh_le s κ x))]
  cases s <;> simp [Dd, Dfw, Dbw, Ad]

set_option maxHeartbeats 3000000 in
-- The forward and reversed levels are evaluated in the finite Euclidean space of one block.
/-- Summing the retained scalar walks gives all six block (L^2) bounds for
the compressed inverse on a source supported in a single block. -/
theorem retained_scalar_inverse_block_L2
    {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {δ B_sf B C_w : ℝ} (hC_w : 0 ≤ C_w) (hB : 0 ≤ B)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hL2 : ScalarWalkL2Claims hM hR hme heM hD V C_w B δ)
    (y p : Bp S) (s t : Bool) (κ ν : Fin 4) (f : Form)
    (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f x = 0) :
    let G' := cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V))
    let W := Real.exp (-(δ / 2 * dB S y p)) * nrm2 S f p
    nrm2 S (G' f) y ≤ 96 * B * aB S y ^ (2 : ℕ) * W ∧
      nrm2 S (Dd s V κ (G' f)) y ≤ 96 * B * aB S y * W ∧
      nrm2 S (Dd s V κ (Dd t V ν (G' f))) y ≤ 96 * B * W ∧
      nrm2 S (Dd s V κ (G' (Dd t V ν f))) y ≤ 96 * B * W ∧
      nrm2 S (G' (Dd s V κ f)) y ≤ 96 * B * aB S y * W ∧
      nrm2 S (G' (Dd s V κ (Dd t V ν f))) y ≤ 96 * B * W := by
  intro G' W
  let H := hCDir (N := N) S hM hR hD
  let C := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD V q)
  let Δ := DeltaS S.toDomSeq V (Wf S V)
  let step := C_w / (S.L : ℝ) ^ S.mM
  let D := DdL s V κ
  let Dt := DdL t V ν
  have hW : 0 ≤ W := mul_nonneg (Real.exp_pos _).le (nrm2_nonneg _ _ _)
  have ha : 0 ≤ aB S y := (aB_pos S y).le
  have hdist : 0 ≤ dB S y p := S.dF_nonneg y.1 p.1
  have hdist' : 0 ≤ dB S p y := S.dF_nonneg p.1 y.1
  have hcomm : dB S p y = dB S y p := S.dF_comm p.1 y.1
  have hLow (l : List Cube) (a b : Bp S) : WalksG.IsLow (ptsB hM hR) (dB S) l a b (dB S a b) :=
    WalksG.isLow_endpoint_distance (ptsB hM hR) (dB S)
      (fun a b c => S.dF_triangle a.1 b.1 c.1) l a b
  have hF (q : Cube) (l : List Cube) :=
    (hL2 q l y p s κ t ν f hf (dB S y p) hdist).1 (hLow l y p)
  have hT (q : Cube) (l : List Cube) :=
    (hL2 q l y p s κ t ν f hf (dB S p y) hdist').2 (hLow l p y)
  let walk (q : Cube) (l : List Cube) (g : Form) := WalksG.walkTerm Δ H C q l g
  have hForward (g : Form) (T : Op) {K : ℝ} (hK : 0 ≤ K)
      (hzero : ∀ q l, y ∉ ptsB2 hM hR q →
        ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, T (walk q l g) x = 0)
      (hbd : ∀ q l, nrm2 S (T (walk q l g)) y ≤ step ^ l.length * K) :
      nrm2 S (T (G' g)) y ≤ 96 * K := by
    let E := (blockL2Eval (N := N) y).comp T
    rw [← norm_blockL2Eval]
    change ‖E (G' g)‖ ≤ _
    apply norm_le_of_scalar_forward_walks hM hR hme heM hD hG V hM₃ hC_w hK hseries
      (fun q => y ∈ ptsB2 hM hR q) (card_ptsB2_le hM hR hM₃ y) g E
    · intro q l hq
      exact blockL2Eval_zero y _ (hzero q l hq)
    · intro q l
      change ‖blockL2Eval y (T (walk q l g))‖ ≤ _
      rw [norm_blockL2Eval]
      exact hbd q l
  have hTranspose (g : Form) {K : ℝ} (hK : 0 ≤ K)
      (hbd : ∀ q l, nrm2 S (scalarDirichletWalkT hM hR hme heM hD V q l g) y ≤
        step ^ l.length * K) :
      nrm2 S (G' g) y ≤ 96 * K := by
    rw [← norm_blockL2Eval]
    apply norm_le_of_scalar_transposed_walks hM hR hme heM hD hG V hC_w hK hseries
      (fun q => y ∈ ptsB2 hM hR q) (card_ptsB2_le hM hR hM₃ y) g (blockL2Eval y)
    · intro q l hq
      apply blockL2Eval_zero
      intro x hx
      apply scalar_dirichlet_transpose_zero_of_output hM hR hme heM hD V
      left
      exact cutoff_zero_off_stencil hM hR hD (WalksG.lastCube q l) y
        (fun hy => hq (ptsB_sub_ptsB2 hM hR (WalksG.lastCube q l) hy)) hx
        (by rw [dinf_self'' S]; omega)
    · intro q l
      rw [norm_blockL2Eval]
      exact hbd q l
  have hOut (q : Cube) (l : List Cube) (g : Form) (hy : y ∉ ptsB2 hM hR q)
      (x : Fine) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :=
    scalar_walk_output_zero hM hR hme heM hD V q l y g
      (fun hy' => hy (ptsB_sub_ptsB2 hM hR q hy')) hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := hForward f 1 (K := B * aB S y ^ (2 : ℕ) * W) (by positivity)
      (fun q l hy x hx => (hOut q l f hy x hx).1)
      (fun q l => (hF q l).1.trans_eq (by dsimp only [W, step]; ring))
    simpa only [one_apply_eq_self, mul_assoc] using hh
  · have hh := hForward f D (K := B * aB S y * W) (by positivity)
      (fun q l hy x hx => (hOut q l f hy x hx).2.1 s κ)
      (fun q l => (hF q l).2.1.trans_eq (by dsimp only [W, step]; ring))
    simpa only [D, DdL_apply, mul_assoc] using hh
  · have hh := hForward f (D * Dt) (K := B * W) (by positivity)
      (fun q l hy _ hx => scalar_walk_second_output_zero hM hR hme heM hD V q l y f hy s t κ ν hx)
      (fun q l => (hF q l).2.2.1.trans_eq (by dsimp only [W, step]; ring))
    simpa only [D, Dt, mul_apply_eq_comp, DdL_apply, mul_assoc] using hh
  · have hh := hForward (Dt f) D (K := B * W) (by positivity)
      (fun q l hy x hx => (hOut q l (Dt f) hy x hx).2.1 s κ)
      (fun q l => (hF q l).2.2.2.trans_eq (by dsimp only [W, step]; ring))
    simpa only [D, Dt, DdL_apply, mul_assoc] using hh
  · have hh := hTranspose (D f) (K := B * aB S y * W) (by positivity)
      (fun q l => (hT q l).1.trans_eq (by dsimp only [W, step]; rw [hcomm]; ring))
    simpa only [D, DdL_apply, mul_assoc] using hh
  · have hh := hTranspose (D (Dt f)) (K := B * W) (by positivity)
      (fun q l => (hT q l).2.trans_eq (by dsimp only [W, step]; rw [hcomm]; ring))
    simpa only [D, Dt, DdL_apply, mul_assoc] using hh

omit [NeZero N] in
set_option maxHeartbeats 1000000 in
-- The local evaluation includes the value term, so the full local constant is summed once.
private theorem scalar_cutoff_holder_bound_of_summed_eval
    (U₀ V : Config N (SequenceAverages.N0 S)) (y : Bp S) (β : ℝ) (f : Form)
    {K : ℝ} (hK : 0 ≤ K)
    (hEval : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (T : Form →ₗ[ℂ] Z)
      (c : ℝ), 0 ≤ c →
      (∀ g J, ScalarCutoffHolderBound U₀ V y β g J → ‖T g‖ ≤ c * J) →
      ‖T f‖ ≤ 96 * (c * K)) :
    ScalarCutoffHolderBound U₀ V y β f (96 * K) := by
  apply scalarCutoffHolderBound_of_eval_bounds U₀ V y β f (mul_nonneg (by norm_num) hK)
  · intro z
    have h := hEval (LinearMap.proj z : Form →ₗ[ℂ] Mat) 1 zero_le_one (fun g J hJ => by
      rw [one_mul]
      have hnonneg : 0 ≤ holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) z => g z) :=
        holderNorm_nonneg
      exact (norm_le_pi_norm g z).trans (by linarith only [hJ.1, hnonneg]))
    simpa only [LinearMap.proj_apply, one_mul] using h
  · intro x x' path hne hd hp z
    have h := hEval (scalarHolderDiffAndValueEval V (S.toDomSeq.sc y.1) β x x' z path)
      1 zero_le_one (fun g J hJ => by
        rw [norm_scalarHolderDiffAndValueEval, norm_scalarHolderDiffEval, one_mul]
        have hD := le_holderNorm (L := S.L) (j := S.toDomSeq.sc y.1) (U := V) (β := β)
          (f := fun (_ : Unit) z => g z) () hne hd hp
        exact (add_le_add hD (norm_le_pi_norm g z)).trans hJ.1)
    simpa only [one_mul] using h
  · intro x x' path hne hd hp
    let c := (SequenceAverages.a0 S * aB S y) ^ (-β)
    have hscale := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
    have hc : 0 ≤ c := Real.rpow_nonneg hscale _
    exact (hEval (scalarHolderDiffEval U₀ S.k β x x' path) c hc (fun g _ hJ => by
      rw [norm_scalarHolderDiffEval]
      have hD := le_holderNorm (L := S.L) (j := S.k) (U := U₀) (β := β)
        (f := fun (_ : Unit) z => g z) () hne hd hp
      exact hD.trans hJ.2)).trans_eq (by ring)

set_option maxHeartbeats 2400000 in
-- Each evaluation is linear after the signed difference and the cutoff.
private theorem retained_scalar_inverse_cutoff_forward_holder_of_walks
    {G : GaugeGroup N} (hG : G.LieInput) (U₀ V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {δ B_sf C_w K : ℝ} (hC_w : 0 ≤ C_w) (hK : 0 ≤ K)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (y : Bp S) (β : ℝ) (ζ : Fine → ℝ)
    (hζ : ∀ x, aB S y ≤ (Blocks.dinf x y.1 : ℝ) → ζ x = 0)
    (b : Bool) (κ : Fin 4) (f : Form) :
    let H := hCDir (N := N) S hM hR hD
    let Gq := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD V q)
    let Δ := DeltaS S.toDomSeq V (Wf S V)
    let C := hmulL ζ * DdL b V κ
    (∀ q l, (toDomainsDirichlet S hM hR hD).InD q →
      (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l) →
      ScalarCutoffHolderBound U₀ V y β (C (WalksG.walkTerm Δ H Gq q l f))
        ((C_w / (S.L : ℝ) ^ S.mM) ^ l.length * K)) →
    ScalarCutoffHolderBound U₀ V y β (C (cinv (piD (S.ef ⁻¹' ΩD)) Δ f)) (96 * K) := by
  classical
  intro H Gq Δ C hWalk
  apply scalar_cutoff_holder_bound_of_summed_eval U₀ V y β _ hK
  intro Z _ _ T c hc hT
  let E := T.comp C
  change ‖E (cinv (piD (S.ef ⁻¹' ΩD)) Δ f)‖ ≤ _
  apply norm_le_of_scalar_forward_walks hM hR hme heM hD hG V hM₃ hC_w (mul_nonneg hc hK) hseries
    (fun q => y.1 ∈ ptsQt hM hR (q := q)) (card_ptsQt_cubes_le hM hR hM₃ y) f E
  · intro q l hy
    change T (C (WalksG.walkTerm Δ H Gq q l f)) = 0
    have hz : C (WalksG.walkTerm Δ H Gq q l f) = 0 :=
      scalar_dirichlet_walk_cutoff_Dd_zero hM hR hD hme heM V q l y f b κ ζ hζ hy
    rw [hz, map_zero]
  · intro q l
    change ‖T (C (WalksG.walkTerm Δ H Gq q l f))‖ ≤ _
    by_cases hactive : (toDomainsDirichlet S hM hR hD).InD q ∧
      (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l)
    · exact (hT _ _ (hWalk q l hactive.1 hactive.2)).trans_eq (by ring)
    · have hEnd : ¬ (toDomainsDirichlet S hM hR hD).InD q ∨
          ¬ (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l) := by tauto
      rw [scalar_dirichlet_walk_zero_of_inactive_end hM hR hD hme heM V q l f hEnd,
        map_zero, map_zero, norm_zero]
      positivity

set_option maxHeartbeats 1700000 in
-- The local and global estimates share the forward walk evaluation.
/-- Cutoff Hölder bounds for the first output difference on the scalar inverse. -/
theorem retained_scalar_inverse_cutoff_output_holder
    {G : GaugeGroup N} (hG : G.LieInput) (U₀ V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {δ B_sf C_w β₀ η B₁ B₂ : ℝ} (hC_w : 0 ≤ C_w) (hB₁ : 0 ≤ B₁)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hHolder : ScalarWalkFullHolderClaims hM hR hme heM hD U₀ V β₀ η C_w B₁ B₂ (δ / 2))
    (y p : Bp S) (β : ℝ) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (ζ : Fine → ℝ)
    {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (b : Bool) (κ : Fin 4) (f : Form) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) (hfA : ∀ x, ‖f x‖ ≤ A) :
    let inv := cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V))
    ScalarCutoffHolderBound U₀ V y β (fun x => (ζ x : ℂ) • Dd b V κ (inv f) x)
      (96 * (B₁ * aB S y * (Z₀ + Zβ) * Real.exp (-(δ / 2 * dB S y p)) * A)) := by
  let K := B₁ * aB S y * (Z₀ + Zβ) * Real.exp (-(δ / 2 * dB S y p)) * A
  have hK : 0 ≤ K := by
    have hy := (aB_pos S y).le
    dsimp only [K]
    positivity
  have hz (x : Fine) (hx : aB S y ≤ (Blocks.dinf x y.1 : ℝ)) : ζ x = 0 := by
    apply hζ.supported x
    unfold aB at hx
    exact_mod_cast hx
  apply retained_scalar_inverse_cutoff_forward_holder_of_walks hM hR hme heM hD hG U₀ V hM₃
    hC_w hK hseries y β ζ hz b κ f
  intro q l hq hLast
  have hdist : 0 ≤ dB S y p := S.dF_nonneg y.1 p.1
  have hLow := WalksG.isLow_endpoint_distance (ptsB hM hR) (dB S)
    (fun a b c => S.dF_triangle a.1 b.1 c.1) l y p
  have h := (hHolder q l hq hLast β hβ hβ₀ y p ζ hZ₀ hZβ hζ b κ b κ f
    (B := 0) hA le_rfl hf hfA (dB S y p) hdist).1 hLow
  let r := (C_w / (S.L : ℝ) ^ S.mM) ^ l.length
  have heq : B₁ * aB S y * ((Z₀ + Zβ) * r * Real.exp (-(δ / 2 * dB S y p))) * A =
      r * K := by
    dsimp only [K]
    ring
  rw [← heq]
  exact h

set_option maxHeartbeats 2600000 in
-- The source difference enters the transposed series, and the last cube controls the cutoff.
/-- Cutoff Hölder bounds for the first source difference on the scalar inverse. -/
theorem retained_scalar_inverse_cutoff_source_holder
    {G : GaugeGroup N} (hG : G.LieInput) (U₀ V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {δ B_sf C_w β₀ η B₁ B₂ : ℝ} (hC_w : 0 ≤ C_w) (hB₁ : 0 ≤ B₁)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hHolder : ScalarWalkFullHolderClaims hM hR hme heM hD U₀ V β₀ η C_w B₁ B₂ (δ / 2))
    (y p : Bp S) (β : ℝ) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (ζ : Fine → ℝ)
    {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (b : Bool) (κ : Fin 4) (f : Form) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) (hfA : ∀ x, ‖f x‖ ≤ A) :
    let inv := cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V))
    ScalarCutoffHolderBound U₀ V y β (fun x => (ζ x : ℂ) • inv (Dd b V κ f) x)
      (96 * (B₁ * aB S y * (Z₀ + Zβ) * Real.exp (-(δ / 2 * dB S y p)) * A)) := by
  classical
  intro inv
  let g := Dd b V κ f
  let C : Op := hmulL ζ
  let K := B₁ * aB S y * (Z₀ + Zβ) * Real.exp (-(δ / 2 * dB S y p)) * A
  have hK : 0 ≤ K := by
    have hy := (aB_pos S y).le
    dsimp only [K]
    positivity
  have hz (x : Fine) (hx : aB S y ≤ (Blocks.dinf x y.1 : ℝ)) : ζ x = 0 := by
    apply hζ.supported x
    unfold aB at hx
    exact_mod_cast hx
  change ScalarCutoffHolderBound U₀ V y β (C (inv g)) (96 * K)
  apply scalar_cutoff_holder_bound_of_summed_eval U₀ V y β _ hK
  intro Z _ _ T c hc hT
  let E := T.comp C
  change ‖E (inv g)‖ ≤ _
  apply norm_le_of_scalar_transposed_walks hM hR hme heM hD hG V hC_w (mul_nonneg hc hK) hseries
    (fun q => y.1 ∈ ptsQt hM hR (q := q)) (card_ptsQt_cubes_le hM hR hM₃ y) g E
  · intro q l hy
    change T (C (scalarDirichletWalkT hM hR hme heM hD V q l g)) = 0
    have h := scalar_dirichlet_transpose_cutoff_zero hM hR hD hme heM V q l y g ζ hz hy
    change C (scalarDirichletWalkT hM hR hme heM hD V q l g) = 0 at h
    rw [h, map_zero]
  · intro q l
    change ‖T (C (scalarDirichletWalkT hM hR hme heM hD V q l g))‖ ≤ _
    by_cases hactive : (toDomainsDirichlet S hM hR hD).InD q ∧
      (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l)
    · have hdist : 0 ≤ dB S y p := S.dF_nonneg y.1 p.1
      have hLow := WalksG.isLow_endpoint_distance (ptsB hM hR) (dB S)
        (fun a b c => S.dF_triangle a.1 b.1 c.1) (q :: l).reverse.tail y p
      have h := (hHolder q l hactive.1 hactive.2 β hβ hβ₀ y p ζ hZ₀ hZβ hζ b κ b κ f
        (B := 0) hA le_rfl hf hfA (dB S y p) hdist).2.1 hLow
      exact (hT _ _ h).trans_eq (by dsimp only [K]; ring)
    · have hEnd : ¬ (toDomainsDirichlet S hM hR hD).InD q ∨
          ¬ (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l) := by tauto
      rw [scalar_dirichlet_transpose_zero_of_inactive_end hM hR hD hme heM V q l g hEnd,
        map_zero, map_zero, norm_zero]
      positivity

set_option maxHeartbeats 1700000 in
-- The input difference changes the source of the same forward sum.
/-- Cutoff Hölder bounds for the mixed difference on the scalar inverse. -/
theorem retained_scalar_inverse_cutoff_mixed_holder
    {G : GaugeGroup N} (hG : G.LieInput) (U₀ V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {δ B_sf C_w β₀ η B₁ B₂ : ℝ} (hC_w : 0 ≤ C_w) (hB₂ : 0 ≤ B₂)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hHolder : ScalarWalkFullHolderClaims hM hR hme heM hD U₀ V β₀ η C_w B₁ B₂ (δ / 2))
    (y p : Bp S) (β : ℝ) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (hβη : β + η ≤ 1) (ζ : Fine → ℝ)
    {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (s t : Bool) (κ ν : Fin 4) (f : Form) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) (hfA : ∀ x, ‖f x‖ ≤ A)
    (hfB : holderNorm S.L (S.toDomSeq.sc p.1) U₀ (β + η) (fun (_ : Unit) x => f x) ≤ B) :
    let inv := cinv (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V))
    ScalarCutoffHolderBound U₀ V y β (fun x => (ζ x : ℂ) • Dd s V κ (inv (Dd t V ν f)) x)
      (96 * (B₂ * (Z₀ + Zβ) * Real.exp (-(δ / 2 * dB S y p)) * (B + A))) := by
  let K := B₂ * (Z₀ + Zβ) * Real.exp (-(δ / 2 * dB S y p)) * (B + A)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hz (x : Fine) (hx : aB S y ≤ (Blocks.dinf x y.1 : ℝ)) : ζ x = 0 := by
    apply hζ.supported x
    unfold aB at hx
    exact_mod_cast hx
  apply retained_scalar_inverse_cutoff_forward_holder_of_walks hM hR hme heM hD hG U₀ V hM₃
    hC_w hK hseries y β ζ hz s κ (Dd t V ν f)
  intro q l hq hLast
  have hdist : 0 ≤ dB S y p := S.dF_nonneg y.1 p.1
  have hLow := WalksG.isLow_endpoint_distance (ptsB hM hR) (dB S)
    (fun a b c => S.dF_triangle a.1 b.1 c.1) l y p
  have h := (hHolder q l hq hLast β hβ hβ₀ y p ζ hZ₀ hZβ hζ s κ t ν f
    hA hB hf hfA (dB S y p) hdist).2.2 hLow hβη hfB
  let r := (C_w / (S.L : ℝ) ^ S.mM) ^ l.length
  have heq : B₂ * ((Z₀ + Zβ) * r * Real.exp (-(δ / 2 * dB S y p))) * (B + A) =
      r * K := by
    dsimp only [K]
    ring
  rw [← heq]
  exact h

end CoreLean.WalkLocal
