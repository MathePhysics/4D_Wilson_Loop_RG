module

public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.DivergenceTranspose
public import CoreLean.WilsonLoop.Core.GradientProducts
import CoreLean.WilsonLoop.Core.CurvatureIncrementLocal
import CoreLean.WilsonLoop.Core.GradientValueProducts
import CoreLean.WilsonLoop.Core.OldTermFunctions
import CoreLean.WilsonLoop.Core.TwoRunTransposeBounds

/-!
# The value entry of the gradient of a triple with small data

The value entry `p` of the gradient of Supplement `eq:gradient-representation` is a sum of products
of a field with a curvature and of two transposes.  This file bounds it at the interior bonds of
`Y(σ)`, for the families of one run, from bounds of the data in `Y(σ)` on one scale `J`.  It is used
for both runs of Supplement `prop:two-run-gradients`, with `J = a_n`.

## Main definitions

* `ParameterFamilies.IsSmallArgumentAt`: the configuration, the argument `A'`, the field `T(A')`,
  the curvatures and the second entry are of size `e` in `Y(σ)`, in units of `J`.

## Main statements

* `ParameterFamilies.N0_add_hessOp_eq`: `𝖭₀(A) + Δ(𝐔)A = D^*_𝐔(F(W) - F(𝐔)) + p`, where `p` is the
  sum of the products of `T(A')` with `F(W)`.
* `ParameterFamilies.exists_gradientValue_le`: the bound `J³‖p‖ ≤ C e`.

## Implementation notes

The form `𝖭₀(A) + Δ(𝐔)A` contains `D^*_𝐔 D_𝐔 A`, so that it has no bound of order `-3` which is
uniform in the spacing, and neither has `𝐉`.  Their transposes are bounded in divergence form
(`WalkLocal.retainedTripleSetLiftTranspose_divergence_le`, Core `eq:minimiser-transpose`).

## References

* Supplement `prop:two-run-gradients`, `eq:gradient-representation`, `eq:gradient-products`,
  `eq:two-run-gradients`.
* Core `eq:minimiser-transpose`, `eq:linearising-transposes`, `lem:potential-gradients`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceIndex WalkLocal WalkFamilies SequenceOperators PairConcrete
  LatticePaths RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers} {T : SeqDom}
  {m n : ℕ} {κ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **Small data of the gradient in `Y(σ)`** (Supplement `prop:two-run-gradients`): on the bonds of
`Y(σ)` the configuration has values in `G`, and `T(A')` has values in `𝔤`; in units of the scale `J`
the forms `A'`, `T(A')`, the plaquettes of `𝐔`, the curvature of `W = e^{iaT(A')}𝐔`, the curl of
`A'` and the second entry `(K, ψ, p)` near `Z(σ)` are at most `e`. The argument `A'` is that of a
form `X` with values in `𝔤ᶜ` which is at most `e` on the whole lattice. -/
structure IsSmallArgumentAt (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
    (A' : Form1 N (SequenceAverages.N0 T)) (J e : ℝ) : Prop where
  /-- `𝐔` has values in `G`. -/
  config_mem : ∀ μ, ∀ x ∈ bondsOf (YSigma (S := T) m n Yc σ) μ, Φ.U μ x ∈ G.carrier
  /-- `A'` agrees in `Y(σ)` with a small form with values in `𝔤ᶜ`. -/
  exists_argument : ∃ X : Form1 N (SequenceAverages.N0 T), (∀ μ x, X μ x ∈ G.lieC) ∧
    landauValueNorm (S := T) (fun _ ↦ 1) (-1) X ≤ e ∧
    ∀ μ, ∀ x ∈ bondsOf (YSigma (S := T) m n Yc σ) μ, A' μ x = X μ x
  /-- `T(A')` has values in `𝔤`. -/
  unshift_mem : ∀ μ, ∀ x ∈ bondsOf (YSigma (S := T) m n Yc σ) μ, E.unshift Yc σ s Φ A' μ x ∈ G.lie
  /-- `J‖T(A')‖ ≤ e`. -/
  unshift_le : ∀ μ, ∀ x ∈ bondsOf (YSigma (S := T) m n Yc σ) μ, J * ‖E.unshift Yc σ s Φ A' μ x‖ ≤ e
  /-- `|𝐔(∂p) - 1| ≤ e (a/J)²`. -/
  plaq_le : BlockHolonomies.PlaqBoundHS Φ.U (YSigma (S := T) m n Yc σ)
    (e * (SequenceAverages.a0 T / J) ^ 2)
  /-- `J²‖F(W)‖ ≤ e`. -/
  curv_moved_le : ∀ μ μ' x, PlaqIn (YSigma (S := T) m n Yc σ) μ μ' x →
    J ^ 2 * ‖curv (aC T) hG (E.movedConfig Yc σ s Φ A') μ μ' x‖ ≤ e
  /-- `J²‖D_𝐔 A'‖ ≤ e`. -/
  curl_le : ∀ μ μ' x, PlaqIn (YSigma (S := T) m n Yc σ) μ μ' x →
    J ^ 2 * ‖D1 (aC T) Φ.U A' μ μ' x‖ ≤ e
  /-- `J²‖K‖ ≤ e`. -/
  tensor_le : ∀ μ μ' x, T.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ) →
    J ^ 2 * ‖Φ.K μ μ' x‖ ≤ e
  /-- `J²‖ψ‖ ≤ e`. -/
  scalar_le : ∀ x, T.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ) →
    J ^ 2 * ‖Φ.ψ x‖ ≤ e
  /-- `J³‖p‖ ≤ e`. -/
  form_le : ∀ μ x, T.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ) →
    J ^ 3 * ‖Φ.p μ x‖ ≤ e

section Entry

variable {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
  {A' : Form1 N (SequenceAverages.N0 T)} {J e : ℝ}

/-- The size of small data is not negative. -/
theorem IsSmallArgumentAt.nonneg (h : E.IsSmallArgumentAt Yc σ s Φ A' J e) : 0 ≤ e := by
  obtain ⟨X, -, hX, -⟩ := h.exists_argument
  exact (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _).trans hX

/-- The curvature of `𝐔` in `Y(σ)`, from its plaquettes: `J²‖F(𝐔)‖ ≤ √N e`. -/
theorem IsSmallArgumentAt.curv_le (h : E.IsSmallArgumentAt Yc σ s Φ A' J e) (hJ : 0 < J)
    {μ μ' : Fin 4} {x : Site (SequenceAverages.N0 T)}
    (hx : PlaqIn (YSigma (S := T) m n Yc σ) μ μ' x) :
    J ^ 2 * ‖curv (aC T) hG Φ.U μ μ' x‖ ≤ √N * e :=
  sq_mul_norm_curv_le_of_plaqBoundHS hG (SequenceAverages.a0_pos T) hJ h.config_mem h.plaq_le hx

/-- **The argument of `μ₁` in divergence form** (Supplement `eq:gradient-representation`,
`eq:gradient-products`): `𝖭₀(A) + Δ(𝐔)A` is the gradient of the action at `A = T(A')` minus the
current, that is `D^*_𝐔(F(W) - F(𝐔))` and the products of `A` with `F(W)`. -/
theorem N0_add_hessOp_eq (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N)
    (A' : Form1 N (SequenceAverages.N0 T)) :
    CoreLean.N0 (aC T) hG Φ.U (E.unshift Yc σ s Φ A') +
        hessOp (aC T) hG Φ.U (E.unshift Yc σ s Φ A') =
      landauDivergenceCurrent Φ.U
        (curv (aC T) hG (E.movedConfig Yc σ s Φ A') - curv (aC T) hG Φ.U) 0
        (bondProduct (gradientCoeff (aC T) Φ.U (E.unshift Yc σ s Φ A'))
          (curv (aC T) hG (E.movedConfig Yc σ s Φ A'))) := by
  have hψ : D0 (aC T) Φ.U (0 : Form0 N (SequenceAverages.N0 T)) = 0 :=
    map_zero (D0L (aC T) Φ.U)
  rw [CoreLean.N0, sub_add_cancel, landauDivergenceCurrent, hψ, add_zero, movedConfig,
    ← gradAction_sub_Ds2, current]
  simp only [← Ds2LinearMap_apply, map_sub]
  abel

/-- **The products of `T(A')` with the moved curvature** (Supplement `eq:gradient-products`) at an
interior bond of `Y(σ)`. -/
theorem IsSmallArgumentAt.norm_bondProduct_le (h : E.IsSmallArgumentAt Yc σ s Φ A' J e)
    (hJ : 0 < J) {μ : Fin 4} {x : Site (SequenceAverages.N0 T)}
    (hI : IsInteriorBond T (YSigma (S := T) m n Yc σ) μ x) :
    J ^ 3 * ‖bondProduct (gradientCoeff (aC T) Φ.U (E.unshift Yc σ s Φ A'))
      (curv (aC T) hG (E.movedConfig Yc σ s Φ A')) μ x‖ ≤ 36 * e ^ 2 := by
  have hdiv {k : ℕ} {t : ℝ} (ht : J ^ k * t ≤ e) : t ≤ e / J ^ k := by
    rwa [le_div_iff₀ (pow_pos hJ k), mul_comm]
  have hA {κ' y} (hy : y ∈ bondsOf (YSigma (S := T) m n Yc σ) κ') :
      ‖E.unshift Yc σ s Φ A' κ' y‖ ≤ e / J := by
    simpa using hdiv (k := 1) (by simpa using h.unshift_le κ' y hy)
  have hF {ν' y} (hP : PlaqIn (YSigma (S := T) m n Yc σ) μ ν' y) :
      ‖curv (aC T) hG (E.movedConfig Yc σ s Φ A') ν' μ y‖ ≤ e / J ^ 2 :=
    hdiv (h.curv_moved_le _ _ _ (RetainedSmallField.plaqIn_swap hP))
  have hM : 0 ≤ e / J := (norm_nonneg _).trans (hA hI.1)
  have key : ‖bondProduct (gradientCoeff (aC T) Φ.U (E.unshift Yc σ s Φ A'))
      (curv (aC T) hG (E.movedConfig Yc σ s Φ A')) μ x‖ ≤ 6 * (6 * (e / J)) * (e / J ^ 2) := by
    refine norm_bondProduct_apply_le μ x (fun ν' b hν ↦ ?_)
      (fun ν' hν ↦ ⟨hF (hI.2 ν' hν).1, hF (hI.2 ν' hν).2⟩) (by positivity)
    have hP := (hI.2 ν' hν).2
    have hy : x - unit _ ν' ∈ bondsOf (YSigma (S := T) m n Yc σ) ν' := ⟨hP.1, hP.2.2.1⟩
    exact norm_gradientCoeff_le (SequenceAverages.a0_pos T) μ ν' x b
      (G.unitary _ (h.config_mem _ _ hy)) (h.unshift_mem _ _ hI.1).1 (h.unshift_mem _ _ hy).1
      (hA hI.1) (hA hy)
  refine (mul_le_mul_of_nonneg_left key (pow_pos hJ 3).le).trans_eq ?_
  field_simp
  ring

/-- **The transposes of the two data of the gradient** (Core `eq:minimiser-transpose`; Supplement
`prop:two-run-gradients`): `μ₁ = Hᵀ(𝖭₀(A) + Δ(𝐔)A)` and `μ₂ = Hᵀ𝐉` are of size `e` in the norm of
order `-3`, for a tensor `K` which is antisymmetric near `Z(σ)`. -/
theorem IsSmallArgumentAt.liftTranspose_le (h : E.IsSmallArgumentAt Yc σ s Φ A' J e)
    (hE : E.HasWalkTerms) (hL : 12 ≤ T.L) (hJ : ∀ x, vectorBlockSpacing T x = J) (he₁ : e ≤ 1)
    (hskew : ∀ μ μ' x, T.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ) →
      Φ.K μ μ' x = -Φ.K μ' μ x)
    {b B : ℝ} (hB : 0 ≤ B) (hop : E.IsTripleAt Yc σ s Φ b B E.θ) :
    retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
        (retainedTripleSetLiftTranspose hG _ (E.operators Yc σ s Φ)
          (CoreLean.N0 (aC T) hG Φ.U (E.unshift Yc σ s Φ A') +
            hessOp (aC T) hG Φ.U (E.unshift Yc σ s Φ A'))) ≤
        divergenceTransposeConst N T.L B E.θ (E.θ / 2) * ((36 + √N) * e) ∧
      retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
        (retainedTripleSetLiftTranspose hG _ (E.operators Yc σ s Φ) Φ.J) ≤
        divergenceTransposeConst N T.L B E.θ (E.θ / 2) * e := by
  have he := h.nonneg
  have hN := mul_nonneg (Real.sqrt_nonneg N) he
  have hJ₀ : 0 < J := hJ 0 ▸ vectorBlockSpacing_pos T 0
  have hV : ∀ μ x, T.ef x ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ) →
      Φ.U μ x ∈ G.carrier := fun μ x hx ↦
    h.config_mem μ x (isInteriorBond_of_mem_enlargement hE.three_le hL hx μ).1
  have key {K : Form2 N (SequenceAverages.N0 T)} {ψ : Form0 N (SequenceAverages.N0 T)}
      {p : Form1 N (SequenceAverages.N0 T)} {M : ℝ} (hM : 0 ≤ M) (hanti) (hK) (hψ) (hp) :=
    retainedTripleSetLiftTranspose_divergence_le (K := K) (ψ := ψ) (p := p) (M := M) hB
      (half_pos E.hθ) (by linarith [E.hθ]) E.hr hE.eight_mul_sq_le_RM hop.bounds
      (norm_Ad_inv_le_of_mem_enlargement hV) hM hanti hK hψ hp
  simp only [hJ] at key
  constructor
  · rw [N0_add_hessOp_eq]
    refine key (by positivity) (fun μ μ' x _ ↦ ?_) (fun μ μ' x hx ↦ ?_) (fun x _ ↦ ?_)
      fun μ x hx ↦ ?_
    · simp only [Pi.sub_apply]
      rw [curv_antisymm _ _ _ μ μ', curv_antisymm _ _ _ μ μ', neg_sub_neg, neg_sub]
    · have hP := plaqIn_of_mem_enlargement hE.three_le hL hx μ μ'
      have h₁ := mul_le_mul_of_nonneg_left (norm_sub_le
        (curv (aC T) hG (E.movedConfig Yc σ s Φ A') μ μ' x) (curv (aC T) hG Φ.U μ μ' x))
        (sq_nonneg J)
      have h₂ := h.curv_le hJ₀ hP
      have h₃ := h.curv_moved_le μ μ' x hP
      simp only [Pi.sub_apply]
      linarith
    · simpa using by positivity
    · refine (h.norm_bondProduct_le hJ₀
        (isInteriorBond_of_mem_enlargement hE.three_le hL hx μ)).trans ?_
      nlinarith
  · exact key he hskew h.tensor_le h.scalar_le h.form_le

/-- **The part of the value entry without the transposes** (Supplement `eq:two-run-gradients`) at an
interior bond of `Y(σ)`. -/
theorem IsSmallArgumentAt.norm_gradientValue_add_transposes_le
    (h : E.IsSmallArgumentAt Yc σ s Φ A' J e) (hJ : ∀ x, vectorBlockSpacing T x = J)
    (he₁ : e ≤ 1) {μ : Fin 4} {x : Site (SequenceAverages.N0 T)}
    (hI : IsInteriorBond T (YSigma (S := T) m n Yc σ) μ x) :
    J ^ 3 * ‖E.gradientValue Yc σ s Φ A' μ x +
      (E.liftTranspose Yc σ s Φ (fderiv ℂ (E.linearise Yc σ s Φ) A')
          (CoreLean.N0 (aC T) hG Φ.U (E.unshift Yc σ s Φ A') +
            hessOp (aC T) hG Φ.U (E.unshift Yc σ s Φ A')) μ x +
        E.liftTranspose Yc σ s Φ (fderiv ℂ (fun X ↦ E.linearise Yc σ s Φ X -
          retainedTripleSetQuadratic (S := T) (ZSigma E.hD m n Yc σ) Φ.U
            (retainedLieProjection hG X).val (retainedLieProjection hG X).val) A') Φ.J μ x)‖ ≤
      (54 * √N + 3 * √N ^ 3) * e := by
  classical
  have he := h.nonneg
  have hN : 1 ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hJ₀ : 0 < J := hJ 0 ▸ vectorBlockSpacing_pos T 0
  have haJ : SequenceAverages.a0 T ≤ J := by
    rw [← hJ 0, vectorBlockSpacing_eq_sp]
    simpa [sp, SequenceAverages.a0] using T.sp_mono (Nat.zero_le (T.toDomSeq.sc 0))
  let D : Finset (Site (SequenceAverages.N0 T)) := (YSigma (S := T) m n Yc σ).toFinset
  have hD : (D : Set _) = YSigma (S := T) m n Yc σ := Set.coe_toFinset _
  have hbD {b : Fin 4 × Site (SequenceAverages.N0 T)} (hb : b ∈ bondsIn D) :
      b.2 ∈ bondsOf (YSigma (S := T) m n Yc σ) b.1 := by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    exact ⟨Set.mem_toFinset.1 h₁, Set.mem_toFinset.1 h₂⟩
  obtain ⟨X, hX, hXe, hAX⟩ := h.exists_argument
  have hdiv {k : ℕ} {t : ℝ} (ht : J ^ k * t ≤ e) : t ≤ e / J ^ k := by
    rwa [le_div_iff₀ (pow_pos hJ₀ k), mul_comm]
  have hdiv' {t : ℝ} (ht : J ^ 2 * t ≤ √N * e) : t ≤ √N * e / J ^ 2 := by
    rwa [le_div_iff₀ (pow_pos hJ₀ 2), mul_comm]
  have hX' (κ' y) : ‖X κ' y‖ ≤ e / J := by
    have h₁ := (landauValue_sample_le (S := T) (fun _ ↦ 1) (-1) X κ' y).trans hXe
    rw [neg_neg, Real.rpow_one, landauSiteWeight, one_mul, hJ] at h₁
    simpa using hdiv (k := 1) (by simpa using h₁)
  have hP {ν' : Fin 4} (hν : ν' ≠ μ) {y} (hy : y = x ∨ y = x - unit _ ν') :
      PlaqIn (YSigma (S := T) m n Yc σ) ν' μ y := by
    rcases hy with rfl | rfl
    exacts [RetainedSmallField.plaqIn_swap (hI.2 ν' hν).1,
      RetainedSmallField.plaqIn_swap (hI.2 ν' hν).2]
  have hA {κ' y} (hy : y ∈ bondsOf (YSigma (S := T) m n Yc σ) κ') :
      IsSelfAdjoint (E.unshift Yc σ s Φ A' κ' y) ∧ ‖E.unshift Yc σ s Φ A' κ' y‖ ≤ e / J :=
    ⟨(h.unshift_mem _ _ hy).1, by
      simpa using hdiv (k := 1) (by simpa using h.unshift_le κ' y hy)⟩
  refine (E.norm_gradientValue_sub_transposes_le Yc σ s Φ A' (D := D) (F := √N * e / J ^ 2) (α := e)
    (r := e) (fun b hb ↦ G.carrier_le_lieCStabilizer (h.config_mem _ _ (hbD hb)))
    (fun b hb ↦ hAX _ _ (hbD hb) ▸ hX _ _) (fun b hb ↦ G.unitary _ (h.config_mem _ _ (hbD hb)))
    (RepArgs.mem_innerBondsIn_of_isInteriorBond (by rwa [hD])) hJ₀ (hA hI.1)
    (fun ν' hν ↦ hA ⟨(hI.2 ν' hν).2.1, (hI.2 ν' hν).2.2.2.1⟩) (fun ν' hν y hy ρ z hz ↦ ?_)
    (fun ν' hν y hy ↦ hdiv' ((h.curv_moved_le _ _ _ (hP hν hy)).trans
      (le_mul_of_one_le_left he hN)))
    (fun ν' hν y hy ↦ hdiv' (h.curv_le hJ₀ (hP hν hy)))
    (fun ν' hν y hy ↦ h.plaq_le _ _ _ (hP hν hy))
    (fun ν' hν y hy ↦ hdiv (h.curl_le _ _ _ (hP hν hy)))).trans ?_
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hP hν hy
    have hz' : z ∈ bondsOf (YSigma (S := T) m n Yc σ) ρ := by
      rcases hz with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      exacts [⟨h₁, h₂⟩, ⟨h₃, by rw [Set.mem_ofPred, add_right_comm]; exact h₄⟩, ⟨h₂, h₄⟩, ⟨h₁, h₃⟩]
    rw [hAX ρ z hz']
    exact hX' ρ z
  · have ht : (SequenceAverages.a0 T / J) ^ 3 ≤ 1 :=
      pow_le_one₀ (div_nonneg (SequenceAverages.a0_pos T).le hJ₀.le) ((div_le_one hJ₀).2 haJ)
    have h₁ : J ^ 3 * (6 * (6 * (e / J)) * (√N * e / J ^ 2) +
        6 * (3 * (e / J)) * (√N * e / J ^ 2)) = 54 * √N * e ^ 2 := by
      field_simp
      ring
    have hs : 0 ≤ 3 * √N ^ 3 := by positivity
    have h₂ : 3 * √N ^ 3 * e ^ 2 * e * (SequenceAverages.a0 T / J) ^ 3 ≤ 3 * √N ^ 3 * e := by
      have h₃ : e ^ 2 * e ≤ e := by nlinarith [mul_nonneg he he]
      calc _ = 3 * √N ^ 3 * (e ^ 2 * e) * (SequenceAverages.a0 T / J) ^ 3 := by ring
        _ ≤ 3 * √N ^ 3 * (e ^ 2 * e) := mul_le_of_le_one_right (by positivity) ht
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ hs
    have h₃ : 54 * √N * e ^ 2 ≤ 54 * √N * e :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    rw [h₁]
    linarith

end Entry

/-- **The bound of the value entry of the gradient** (Supplement `prop:two-run-gradients`,
`eq:two-run-gradients`), for the families of one run and data of size `e` in `Y(σ)` on the scale
`J`: `J³‖p‖ ≤ C e` at the interior bonds of `Y(σ)`, with `C` and the threshold of `e` depending on
`N`, `G` and the numbers `ν` only. -/
theorem exists_gradientValue_le (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ {T : SeqDom} {m n : ℕ} {E : ParameterFamilies T hG m n ν.κfam}
      {b b' : ℝ}, ν.IsNumbersOf E b → E.HasWalkTerms → 12 ≤ T.L →
      ∀ {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
      {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N},
      E.IsDefinedAt Yc σ s Φ → E.IsTripleAt Yc σ s Φ b' ν.Bs ν.θ →
      ∀ {A' : Form1 N (SequenceAverages.N0 T)} {J e : ℝ}, (∀ x, vectorBlockSpacing T x = J) →
      E.IsSmallArgumentAt Yc σ s Φ A' J e → e ≤ c →
      ∀ μ x, IsInteriorBond T (YSigma (S := T) m n Yc σ) μ x →
        J ^ 3 * ‖E.gradientValue Yc σ s Φ A' μ x‖ ≤ C * e := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_liftTranspose_le_layer hν
  let K := divergenceTransposeConst N ν.L |ν.Bs| ν.θ (ν.θ / 2)
  have hK : 0 ≤ K := divergenceTransposeConst_nonneg N ν.L _ _ (abs_nonneg _)
  refine ⟨min c 1, by positivity, 54 * √N + 3 * √N ^ 3 + (37 + √N) * (C * K), by positivity, ?_⟩
  intro T m n E b b' num hE hL Yc σ s Φ hdef htriple A' J e hJ h hec μ x hI
  obtain ⟨hec, he₁⟩ := le_min_iff.1 hec
  have hB : 0 ≤ ν.Bs := by
    obtain ⟨B⟩ := hν.exists_rowBounds
    exact zero_le_one.trans B.linearising.one_le_Bs
  obtain ⟨hμ₁, hμ₂⟩ := h.liftTranspose_le hE hL hJ he₁ (fun μ μ' x _ ↦ hdef.skew μ μ' x) hB
    (num.θ_eq.symm ▸ htriple)
  have hKT : divergenceTransposeConst N T.L ν.Bs E.θ (E.θ / 2) = K := by
    simp only [K, num.L_eq, num.θ_eq, abs_of_nonneg hB]
  rw [hKT] at hμ₁ hμ₂
  have h₀ := h.norm_gradientValue_add_transposes_le hJ he₁ hI
  obtain ⟨X, hX, hXe, hAX⟩ := h.exists_argument
  have hu : 0 ≤ landauValueNorm (S := T) (fun _ ↦ 1) (-1) X :=
    retainedLinearisingValue_nonneg _ (fun _ ↦ zero_le_one) X
  have hpt (F : Form1 N (SequenceAverages.N0 T)) {t : ℝ}
      (hF : landauValueNorm (S := T) (fun _ ↦ 1) (-3) F ≤ t) : J ^ 3 * ‖F μ x‖ ≤ t := by
    have h₁ := (landauValue_sample_le (S := T) (fun _ ↦ 1) (-3) F μ x).trans hF
    rwa [neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, landauSiteWeight,
      one_mul, hJ] at h₁
  have hX₁ := hXe.trans he₁
  have h₁ := hpt _ ((H num hE hL hdef htriple X A' hX (hXe.trans hec) hAX _).1.trans
    (mul_le_mul (mul_le_of_le_one_right hC hX₁) hμ₁ (retainedTripleSetLayerOrderThreeNorm_nonneg _ _
      (fun _ ↦ zero_le_one) _) hC))
  have h₂ := hpt _ ((H num hE hL hdef htriple X A' hX (hXe.trans hec) hAX _).2.trans
    (mul_le_mul (mul_le_of_le_one_right hC (pow_le_one₀ hu hX₁)) hμ₂
      (retainedTripleSetLayerOrderThreeNorm_nonneg _ _ (fun _ ↦ zero_le_one) _) hC))
  have hJ₀ : 0 < J := hJ 0 ▸ vectorBlockSpacing_pos T 0
  have hJ₃ := (pow_pos hJ₀ 3).le
  have htri {a b c : Mat} : J ^ 3 * ‖a‖ ≤ J ^ 3 * ‖a + (b + c)‖ + (J ^ 3 * ‖b‖ + J ^ 3 * ‖c‖) := by
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hJ₃
    have h₃ := norm_sub_le (a + (b + c)) (b + c)
    rw [add_sub_cancel_right] at h₃
    linarith [norm_add_le b c]
  refine htri.trans ((add_le_add h₀ (add_le_add h₁ h₂)).trans_eq ?_)
  ring

end CoreLean.WilsonLoop.ParameterFamilies
