import CoreLean.RetainedLandauDivergenceLocal

/-! Weighted local commutator bounds for the divergence-form vertex. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a0 S * aB S y)

/-- The unweighted local order-minus-two norm bounds both samples
on each enlarged determining cube and their transported differences. -/
theorem landauLocalHolder_unit_inputs {ι : Type*} [Finite ι]
    (V : Config N (SequenceAverages.N0 S)) (f : ι → Scalars) {β γ : ℝ} (y : Bp S)
    (hF : landauLocalHolderNorm V (fun _ => 1) β (-2) f ≤ γ) :
    let D := γ / spacing[y]^2
    (∀ i x, Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1 → ‖f i x‖ ≤ D) ∧
    ∀ i x x' (path : List Bnd), Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1 →
      Blocks.dinf x' y.1 < S.L^S.toDomSeq.sc y.1 → x ≠ x' →
      Blocks.d1 x x' ≤ S.L^S.toDomSeq.sc y.1 → IsShortest x x' path →
      ‖Ad (V.hol path) (f i x') - f i x‖ ≤ ((Blocks.d1 x x' : ℝ) / aB S y)^β * D := by
  intro D
  let j (p : Bp S) := S.toDomSeq.sc p.1
  let cube (p : Bp S) : Set Fine := {x | Blocks.dinf p.1 x < S.L ^ j p}
  let values (p : Bp S) : Set ℝ := {t | ∃ i x, x ∈ cube p ∧ t = ‖f i x‖}
  let terms (p : Bp S) : Set ℝ := {t | ∃ i x x' path,
    x ∈ cube p ∧ x' ∈ cube p ∧ x ≠ x' ∧ Blocks.d1 x x' ≤ S.L ^ j p ∧ IsShortest x x' path ∧
    t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j p)^(-β) * ‖Ad (V.hol path) (f i x') - f i x‖}
  let P (p : Bp S) := sSup (values p)
  let H (p : Bp S) := sSup (terms p)
  have ha : 0 < spacing[y] := mul_pos (a0_pos S) (aB_pos S y)
  have hValue : BddAbove (values y) := by
    refine ((Set.finite_range (fun q : ι × Fine => ‖f q.1 q.2‖)).subset ?_).bddAbove
    rintro t ⟨i, x, _, rfl⟩
    exact ⟨(i, x), rfl⟩
  have hTerm : BddAbove (terms y) := by
    apply (holderTerms_finite (L := S.L) (j := j y) (U := V) (β := β) (f := f)).bddAbove.mono
    rintro t ⟨i, x, x', path, _, _, hne, hd, hp, rfl⟩
    exact ⟨i, x, x', path, hne, hd, hp, rfl⟩
  have hP : 0 ≤ P y := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨_, _, _, rfl⟩
    exact norm_nonneg _
  have hH : 0 ≤ H y := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    positivity
  have hAt : (1 : ℝ) * spacing[y]^(-(-2 : ℝ)) * (P y + H y) ≤
      landauLocalHolderNorm V (fun _ => 1) β (-2) f :=
    le_ciSup (Set.finite_range (fun p : Bp S => (1 : ℝ) *
      spacing[p]^(-(-2 : ℝ)) * (P p + H p))).bddAbove y
  have hBoth := hAt.trans hF
  rw [one_mul, show -(-2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hBoth
  have hBlock : P y + H y ≤ D := by apply (le_div_iff₀ (pow_pos ha 2)).mpr; simpa only [mul_comm] using hBoth
  have hCube (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ j y) : x ∈ cube y := by
    change Blocks.dinf y.1 x < S.L ^ j y
    rwa [Blocks.dinf_comm y.1 x]
  refine ⟨fun i x hx => (le_csSup hValue ⟨i, x, hCube x hx, rfl⟩).trans
    ((le_add_of_nonneg_right hH).trans hBlock), ?_⟩
  intro i x x' path hx hx' hne hd hp
  apply (term_le_iff hne S.Lpos _ _).mp
  exact (le_csSup hTerm ⟨i, x, x', path, hCube x hx, hCube x' hx', hne, hd, hp, rfl⟩).trans
    ((le_add_of_nonneg_left hP).trans hBlock)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
-- Bound the commutator after transporting both arguments along the same shortest path.
/-- The weighted (C^{0,eta}) bound for the commutator in the
two-form and scalar parts of the Landau vertex. -/
theorem retained_landau_localHolder_commutator {ι : Type*} [Finite ι]
    (V : Config N (SequenceAverages.N0 S)) {ρ β γ M : ℝ}
    (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (hTrans : ∀ y, VectorBlockTransports S V y 2)
    (f : ι → Scalars) (lam : Scalars)
    (hF : landauLocalHolderNorm V (fun _ => 1) β (-2) f ≤ γ)
    (hLam : ∀ x, landauSiteWeight w x * ‖lam x‖ ≤ M)
    (hGrad : ∀ b κ x, landauSiteWeight w x * vectorBlockSpacing S x *
      ‖physicalScalarDifference S V b κ lam x‖ ≤ M) :
    landauLocalHolderNorm V w β (-2) (fun i x => Complex.I • brk (f i x) (lam x)) ≤
      10 * ((S.L : ℝ)^3 * Real.exp (ρ * (8 * S.L + 2))) * γ * M := by
  letI : Nonempty (Bp S) := ⟨⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩⟩
  let g := fun i x => Complex.I • brk (f i x) (lam x)
  unfold landauLocalHolderNorm
  apply ciSup_le
  intro y
  let E := (S.L : ℝ)^3 * Real.exp (ρ * (8 * S.L + 2))
  let K := γ / spacing[y]^2
  let D := E * M / w y
  have ha : 0 < spacing[y] := mul_pos (a0_pos S) (aB_pos S y)
  have hK : 0 ≤ K := div_nonneg hγ (sq_nonneg _)
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (by dsimp only [E]; positivity) hM) (hw.1 y).le
  obtain ⟨hKV, hKH⟩ := landauLocalHolder_unit_inputs V f y hF
  have hLV : ∀ x, Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1 → ‖lam x‖ ≤ D := by
    have h := (retained_landau_scalar_local_holder_of_gradient V hρ hβ hβ₁ hM hRM
      w hw y (hTrans y) lam 0 (by norm_num) (by simpa only [pow_zero, mul_one] using hLam)
      (by simpa only [zero_add, pow_one] using hGrad)).1
    simpa only [pow_zero, mul_one] using h
  have hLH : ∀ x x' (path : List Bnd), Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1 →
      Blocks.d1 x x' ≤ S.L^S.toDomSeq.sc y.1 → IsShortest x x' path →
      ‖Ad (V.hol path) (lam x') - lam x‖ ≤ 2 * (((Blocks.d1 x x' : ℝ) / aB S y)^β) * D := by
    have h := (retained_landau_scalar_local_holder_of_gradient V hρ hβ hβ₁ hM hRM
      w hw y (hTrans y) lam 0 (by norm_num) (by simpa only [pow_zero, mul_one] using hLam)
      (by simpa only [zero_add, pow_one] using hGrad)).2
    simpa only [pow_zero, mul_one] using h
  have hCube (x : Fine) (hx : Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1) :
      Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by rwa [Blocks.dinf_comm]
  have hV (i : ι) (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) :
      ‖g i x‖ ≤ 2 * K * D := by
    change ‖Complex.I • brk (f i x) (lam x)‖ ≤ _
    rw [norm_smul, Complex.norm_I, one_mul]
    exact brk_le_of (hKV i x hx) (hLV x hx)
  have hH (i : ι) (x x' : Fine) (path : List Bnd)
      (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
      (hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1)
      (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1)
      (hp : IsShortest x x' path) :
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^S.toDomSeq.sc y.1)^(-β) *
        ‖Ad (V.hol path) (g i x') - g i x‖ ≤ 8 * K * D := by
    apply (term_le_iff hne S.Lpos _ _).mpr
    let t := ((Blocks.d1 x x' : ℝ) / aB S y)^β
    let u := V.hol path
    have ht : 0 ≤ t :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _
    have hAd : ‖Ad u (lam x')‖ ≤ 2 * D :=
      (hTrans y x path (Or.inl hx) hp.1 (hp.2.2.le.trans hd) (lam x')).trans
        (mul_le_mul_of_nonneg_left (hLV x' hx') (by norm_num))
    have hEq : brk (Ad u (f i x')) (Ad u (lam x')) - brk (f i x) (lam x) =
        brk (Ad u (f i x') - f i x) (Ad u (lam x')) +
          brk (f i x) (Ad u (lam x') - lam x) := by
      rw [brk_sub_left, brk_sub_right]
      abel
    change ‖Ad u (Complex.I • brk (f i x') (lam x')) - Complex.I • brk (f i x) (lam x)‖ ≤
      t * (8 * K * D)
    rw [Ad_smul, Ad_brk, ← smul_sub, norm_smul, Complex.norm_I, one_mul, hEq]
    have h₁ := brk_le_of (hKH i x x' path hx hx' hne hd hp) hAd
    have h₂ := brk_le_of (hKV i x hx) (hLH x x' path hx hd hp)
    exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by dsimp only [t]; ring)
  have hSup : sSup {s | ∃ i x, Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1 ∧ s = ‖g i x‖} ≤
      2 * K * D := by
    refine Real.sSup_le ?_ (by positivity)
    rintro t ⟨i, x, hx, rfl⟩
    exact hV i x (hCube x hx)
  have hMod : sSup {s | ∃ (i : ι) (x x' : Fine) (path : List Bnd),
      Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1 ∧
      Blocks.dinf y.1 x' < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
      s = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^S.toDomSeq.sc y.1)^(-β) *
        ‖Ad (V.hol path) (g i x') - g i x‖} ≤ 8 * K * D := by
    refine Real.sSup_le ?_ (by positivity)
    rintro s ⟨i, x, x', path, hx, hx', hne, hd, hp, rfl⟩
    exact hH i x x' path (hCube x hx) (hCube x' hx') hne hd hp
  simp only [Set.mem_setOf_eq, show -(-2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left (add_le_add hSup hMod)
    (mul_nonneg (hw.1 y).le (sq_nonneg _))).trans_eq ?_
  have ha := mul_pos (a0_pos S) (aB_pos S y)
  dsimp only [K, D]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = 10 * E * γ * M * ((w y * (w y)⁻¹) * (spacing[y]^2 * (spacing[y]^2)⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hw.1 y).ne', mul_inv_cancel₀ (pow_pos ha 2).ne', mul_one, mul_one]

end

end CoreLean.WalkLocal
