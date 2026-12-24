module

public import CoreLean.RetainedSchauderComplete
public import CoreLean.SchauderVector

@[expose] public section

/-! The vector Schauder corollary on the physical torus Green operator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SFBounds SmallFieldBlocks SequenceAverages SequenceOperators
  PairConcrete Transports VecUnits
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

/-- The small local chart bound required by the vector remainder. -/
def retainedVectorSchauderGaugeCutoff (N : ℕ) : ℝ :=
  min (1 / 32) ((1 / 3) * (1 / (48 * Real.sqrt N)))

/-- Hypothesis (a) of the vector corollary on the same physical cube. -/
def RetainedVectorSchauderLocalGauge (G : GaugeGroup N) (V : Config N (SequenceAverages.N0 S))
    (y : Bp S) : Prop :=
  ∃ (u : Fine → Matˣ) (A : Forms),
    (∀ x, u x ∈ G.carrier) ∧ (∀ x ∉ schauderCube y 4, u x = 1) ∧
    (∀ i x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      A i x ∈ G.lieC ∧ spacing[y] * ‖A i x‖ ≤ retainedVectorSchauderGaugeCutoff N ∧
      (V.gauge u) i x = expU (Complex.I • ((a0 S : ℂ) • A i x))) ∧
    ∀ i j x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      x + unit _ j ∈ schauderCube y 4 → x + unit _ j + unit _ i ∈ schauderCube y 4 →
      spacing[y] ^ 2 * ‖Dfw (a0 S : ℂ) RelativeAverage.oneC j (A i) x‖ ≤
        retainedVectorSchauderGaugeCutoff N

/-- The vector constraint on the inner cube uses the supremum over the
bonds of the enlarged cube. -/
def RetainedVectorSchauderConstraint (V : Config N (SequenceAverages.N0 S))
    (y : Bp S) (qQ : ℝ) : Prop :=
  ∀ i x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    ∀ (f : Forms) (M : ℝ), 0 ≤ M →
      (∀ j z, z ∈ schauderCube y (4 + S.L) →
        z + unit _ j ∈ schauderCube y (4 + S.L) → ‖f j z‖ ≤ M) →
      ‖constraintOp S (fun _ => True) logM V 1 f i x‖ ≤ qQ * M / spacing[p] ^ 2

/-- The cutoff vector mixed-difference estimate at quarter decay rate. -/
def RetainedVectorSchauderClaims {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (r β qQ BS : ℝ) : Prop :=
  ∀ (y p : Bp S), RetainedVectorSchauderLocalGauge G V y →
    RetainedVectorSchauderConstraint V y qQ →
    ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ →
      BlockHolderCutoff S y β ζ Z₀ Zβ →
    ∀ (J : Forms), (∀ i z, J i z ∈ G.lieC) → (∀ i z, z ∉ block[p] → J i z = 0) →
    ∀ κ ν : Fin 4,
      let G₀ := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' Set.univ) (aC_ne S)
      let v := G₀ (vectorSignedDiff false (a0 S : ℂ) V κ J)
      holderNorm S.L (S.toDomSeq.sc y.1) V β
        (fun i => hmulL ζ (vectorSignedDiff true (a0 S : ℂ) V ν v i)) ≤
        BS * (Zβ + Z₀) * Real.exp (-(r / 4 * dB S y p)) *
          (holderNorm S.L (S.toDomSeq.sc p.1) V β J + ‖J‖)

/-- The physical vector Schauder corollary with the torus as its
Dirichlet domain and a constant uniform over the two propagator alternatives. -/
def RetainedVectorSchauderTheorem {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (c₄ : ℝ) : Prop :=
  ∃ m_sf mW R₁ : ℕ, 2 ≤ m_sf ∧ m_sf ≤ mW ∧ 10 ≤ L ^ mW ∧ 21 * L ≤ R₁ ∧
    ∃ a r : ℝ, 0 < a ∧ a ≤ 1 / (32 * (L : ℝ)) ∧
      a ≤ c₄ / (30 * Real.sqrt N * (L : ℝ) ^ 5) ∧ 0 < r ∧
    ∀ β qQ : ℝ, 0 < β → β < 1 → 1 ≤ qQ →
    ∃ BS : ℝ, 0 < BS ∧
      ∀ S : SeqDom, S.L = L → R₁ ≤ S.R →
      max (4 * (S.L : ℝ) ^ 2) (S.toContSeq.r1 (1 / 2) (r / 2)) ≤
        ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 16 ≤ ellT S.L S.mT →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S Set.univ) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)),
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' Set.univ) → A μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' Set.univ)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
        ((mW ≤ S.mM ∧ 10 * S.L ^ S.mM < S.L ^ S.mT ∧
          ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR Set.univ) ∨
          (m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
            (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
        RetainedVectorSchauderClaims hG
          (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Set.univ) A)) r β qQ BS
-- Use a source array with only one nonzero directional component.
/-- The vector Green value and gradient for a single backward source,
evaluated on any determining block. -/
theorem retained_vector_schauder_source_rows {G : GaugeGroup N} (hG : G.LieInput)
    {U V : Config N (SequenceAverages.N0 S)} {r β ε B₀ Bβ B'₀ B'β : ℝ}
    (hP : VectorPhysicalPropagatorClaims hG Set.univ U V r β ε B₀ Bβ B'₀ B'β)
    (q p : Bp S) (x : Fine) (hx : x ∈ block[q])
    (J : Forms) (hSupp : ∀ i z, z ∉ block[p] → J i z = 0) (κ : Fin 4) :
    let G' := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' Set.univ) (aC_ne S)
    let v := G' (vectorSignedDiff false (a0 S : ℂ) V κ J)
    let H := holderNorm S.L (S.toDomSeq.sc p.1) U ε J
    ∀ i, ‖v i x‖ ≤ (B₀ * Real.exp (-(r * dB S q p))) * (spacing[q] * ‖J‖) ∧
      ∀ b ν, ‖vectorSignedDiff b (a0 S : ℂ) V ν v i x‖ ≤
        (B'₀ * Real.exp (-(r * dB S q p))) * (H + ‖J‖) := by
  classical
  intro G' v H i
  let F : Fin 4 → Forms := fun σ => if σ = κ then J else 0
  have hH : 0 ≤ H := holderNorm_nonneg
  have hJVal (j : Fin 4) (z : Fine) : ‖J j z‖ ≤ ‖J‖ :=
    (norm_le_pi_norm (J j) z).trans (norm_le_pi_norm J j)
  have hFVal (σ j : Fin 4) (z : Fine) : ‖F σ j z‖ ≤ ‖J‖ := by
    by_cases h : σ = κ
    · simpa only [F, ite_eq_left h] using hJVal j z
    · simp only [F, ite_eq_right h, Pi.zero_apply, norm_zero, norm_nonneg]
  have hFSupp (σ : Fin 4) : SuppIn (↑block[p] : Set Fine) (F σ) := by
    intro j z hz
    by_cases h : σ = κ
    · simpa only [F, ite_eq_left h] using hSupp j z hz
    · simp only [F, ite_eq_right h, Pi.zero_apply]
  have hFHolder (σ j : Fin 4) :
      holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) => F σ j) ≤ H := by
    refine (holderNorm_le_iff hH).2 fun _ z z' γ hne hd hp => ?_
    by_cases h : σ = κ
    · simpa only [F, ite_eq_left h] using le_holderNorm (f := J) (U := U) (β := ε) j hne hd hp
    · simpa only [F, ite_eq_right h, Pi.zero_apply, Ad, Matrix.mul_zero, Matrix.zero_mul,
        sub_zero, norm_zero, mul_zero] using hH
  have hDiv : physicalVectorDivergence false (a0 S : ℂ) V F =
      vectorSignedDiff false (a0 S : ℂ) V κ J := by
    rw [physicalVectorDivergence_eq_sum, Finset.sum_eq_single κ]
    · rw [show F κ = J by simp only [F, ite_eq_left rfl]]
    · intro j _ hj
      rw [show F j = 0 by simp only [F, ite_eq_right hj], map_zero]
    · simp
  constructor
  · have h := (hP.sourcePointwise q p x hx true false i κ F ‖J‖ (norm_nonneg _) hFVal).1 hFSupp
    rwa [hDiv] at h
  · intro b ν
    have h := (hP.sourcePointwise q p x hx b false i ν F ‖J‖ (norm_nonneg _) hFVal).2
      (fun σ j z hz => hFSupp σ j z (fun hm => (not_lt.mpr hz) (dinf_lt_of_blk S hm)))
      H hH hFHolder
    rwa [hDiv] at h

/-- The vector value and all signed first derivatives on the enlarged
cube, with the same block-to-cube coefficient as the scalar estimate. -/
theorem retained_vector_schauder_cube_inputs {G : GaugeGroup N} (hG : G.LieInput)
    {U V : Config N (SequenceAverages.N0 S)} {r β ε B₀ Bβ B'₀ B'β : ℝ}
    (hP : VectorPhysicalPropagatorClaims hG Set.univ U V r β ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀)
    (hRM : 4 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y p : Bp S) (J : Forms) (hSupp : ∀ i z, z ∉ block[p] → J i z = 0) (κ : Fin 4) :
    let G' := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' Set.univ) (aC_ne S)
    let v := G' (vectorSignedDiff false (a0 S : ℂ) V κ J)
    let Λ := holderNorm S.L (S.toDomSeq.sc p.1) U ε J + ‖J‖
    let T := retainedSchauderInputConstant S.L r B₀ B'₀ * Real.exp (-(r * dB S y p)) * Λ
    ∀ x ∈ schauderCube y (4 + S.L), ∀ i,
      ‖v i x‖ ≤ T * spacing[y] ∧ ∀ b ν, ‖vectorSignedDiff b (a0 S : ℂ) V ν v i x‖ ≤ T := by
  intro G' v Λ T x hx i
  let q : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let d := 4 * (S.L : ℝ) * (4 + 2 * S.L)
  let W := retainedSchauderInputConstant S.L r B₀ B'₀
  have hH : 0 ≤ holderNorm S.L (S.toDomSeq.sc p.1) U ε J := holderNorm_nonneg
  have hΛval : ‖J‖ ≤ Λ := le_add_of_nonneg_left hH
  have hΛ : 0 ≤ Λ := add_nonneg hH (norm_nonneg _)
  obtain ⟨_, hScale, hDist⟩ := retained_schauder_cube_geometry hRM y x hx
  have ha (q : Bp S) : 0 < spacing[q] := mul_pos (a0_pos S) (aB_pos S q)
  have hSpacing : spacing[q] ≤ S.L * spacing[y] := by
    have hs : aB S q ≤ (S.L : ℝ) * aB S y := by
      unfold aB
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hScale
    exact (mul_le_mul_of_nonneg_left hs (a0_pos S).le).trans_eq (by ring)
  have hTri : dB S y p ≤ dB S y q + dB S q p := S.dF_triangle y.1 q.1 p.1
  have hWval : Real.exp (r * d) * (B₀ * S.L) ≤ W :=
    mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  have hWgrad : Real.exp (r * d) * (B'₀ * 1) ≤ W := by
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  have hRow := retained_vector_schauder_source_rows hG hP q p x (mem_blk_bc S x) J hSupp κ i
  constructor
  · have hv : ‖v i x‖ ≤ B₀ * spacing[q] * Real.exp (-(r * dB S q p)) * ‖J‖ :=
      hRow.1.trans_eq (by ring)
    exact (InteriorSchauder.schauder_input hB₀ (ha q).le hSpacing (ha y).le hr hTri hDist
      (norm_nonneg _) hΛval hWval hv).trans_eq (by dsimp only [W, T]; ring)
  · intro b ν
    have hv : ‖vectorSignedDiff b (a0 S : ℂ) V ν v i x‖ ≤
        B'₀ * 1 * Real.exp (-(r * dB S q p)) * Λ :=
      (hRow.2 b ν).trans_eq (by dsimp only [Λ]; ring)
    exact (InteriorSchauder.schauder_input hB'₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 1 * 1) (by norm_num) hr hTri hDist
      hΛ le_rfl hWgrad hv).trans_eq (by dsimp only [W, T]; ring)

end

end CoreLean.WalkLocal
