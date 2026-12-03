import CoreLean.WalkVectorDirichletElliptic
import CoreLean.WalkVectorDirichletScaledWeight

/-! Inverse-spacing bound for the differentiated elliptic remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators CompressedInverse BlockCalc SmallPlaquettes WalkCommutators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

open scoped Classical in
set_option maxRecDepth 3800 in
set_option maxHeartbeats 6800000 in
/-- The elliptic commutator applied to an order-one Green value and an
order-zero gradient has inverse-spacing profile. The change of local
weight is absorbed in the exponential decay. -/
theorem vector_dirichlet_source_elliptic_bound_of_site_profiles
    (U : Config N (SequenceAverages.N0 S))
    (hM2 : 2 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRMT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hFine : 1 < SequenceAverages.N0 S) (J : Forms) (μ : Fin 4) (x y₀ : Fine) (hx : S.ef x ∈ ΩD)
    {V₀ G₀ ω K ρ C1 C2 : ℝ} (hV₀ : 0 ≤ V₀) (hG₀ : 0 ≤ G₀)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (hlink : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let a := SequenceAverages.a0 T
    let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    let H : Op := HL (hWDir S hM hR hD q)
    let v := vectorCubeGreen hM hR hme heM hD hG U q (H J)
    let k₁ := 776 * max C1 3 * S.L + 3
    let k₂ := (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 2
    let B := 160 * k₁ * (S.L : ℝ) ^ 2 * G₀ +
      (10 * k₂ * (S.L : ℝ) ^ 4 + 504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * (S.L : ℝ) ^ 3 +
        768 * N * K ^ 2 * k₁ * (S.L : ℝ) ^ 4) * V₀
    ε ≤ ρ / 4 →
    (∀ k ν : Fin 4, ∀ t : Site (SequenceAverages.N0 T), ‖Dfw (a : ℂ) U ν (v k) t‖ ≤
      G₀ * Real.exp (-(ρ * T.dF t y₀))) →
    (∀ k, ∀ t : Site (SequenceAverages.N0 T), ‖v k t‖ ≤
      vectorBlockSpacing T t * V₀ * Real.exp (-(ρ * T.dF t y₀))) →
    (∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖((plaq U μ' ν' y : GLN) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) →
    (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
        q ∈ QB T → ‖Qat T U F q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖) →
    ‖(H (Asop S hG U v) - Asop S hG U (H v)) μ x‖ ≤
      B / (S.L : ℝ) ^ S.mM * Real.exp (16 * (S.L : ℝ) * ρ) *
        (S.L * (vectorBlockSpacing T x)⁻¹) * Real.exp (-(ρ / 2 * T.dF x y₀)) := by
  dsimp only
  intro hε₄ hGrad hVal hP hQ
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let a := SequenceAverages.a0 T
  let H : Op := HL (hWDir S hM hR hD q)
  let v := vectorCubeGreen hM hR hme heM hD hG U q (H J)
  let L := (S.L : ℝ)
  let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let σ := ρ - ε
  let s := vectorBlockSpacing T
  let c := L * (s x)⁻¹ * Real.exp (ε * T.dF x y₀)
  have hL₁ : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have ha : 0 < a := SequenceAverages.a0_pos T
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg hL₁) (by positivity)
  have hσ : 0 ≤ σ := by dsimp only [σ]; linarith only [hε₄, hρ]
  have hσε : ρ / 2 ≤ σ - ε := by dsimp only [σ]; linarith only [hε₄]
  have hc : 0 ≤ c := by dsimp only [c, L]; have := vectorBlockSpacing_pos T x; positivity
  have hs (t : Site (SequenceAverages.N0 T)) : 0 < s t := vectorBlockSpacing_pos T t
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hX : 0 ≤ L * (s x)⁻¹ := mul_nonneg hL (inv_nonneg.mpr (hs x).le)
  have he (t : Site (SequenceAverages.N0 T)) :
      (s t)⁻¹ * Real.exp (-(ρ * T.dF t y₀)) ≤ c * Real.exp (-(σ * T.dF t y₀)) := by
    have hscale : s x ≤ L * s t * Real.exp (ε * T.dF t x) := by
      have hh := mul_le_mul_of_nonneg_left (pow_sc_le_dF T t x).1 ha.le
      change a * (T.L : ℝ) ^ T.toDomSeq.sc x ≤
        a * ((T.L : ℝ) * (T.L : ℝ) ^ T.toDomSeq.sc t * Real.exp (ε * T.dF t x)) at hh
      exact hh.trans_eq (by dsimp only [s, vectorBlockSpacing, L, a]; ring)
    have hInv : (s t)⁻¹ ≤ (L * (s x)⁻¹) * Real.exp (ε * T.dF t x) := by
      calc
        _ = ((s t)⁻¹ * s x) * (s x)⁻¹ := by field_simp [(hs x).ne']
        _ ≤ (L * Real.exp (ε * T.dF t x)) * (s x)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (hs x).le)
          rw [mul_comm (s t)⁻¹, ← div_eq_mul_inv, div_le_iff₀ (hs t)]
          exact hscale.trans_eq (by ring)
        _ = _ := by ring
    calc
      _ ≤ ((L * (s x)⁻¹) * Real.exp (ε * T.dF t x)) * Real.exp (-(ρ * T.dF t y₀)) :=
        mul_le_mul_of_nonneg_right hInv (Real.exp_pos _).le
      _ = (L * (s x)⁻¹) * Real.exp (ε * T.dF t x - ρ * T.dF t y₀) := by
        rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ (L * (s x)⁻¹) * Real.exp (ε * T.dF x y₀ - σ * T.dF t y₀) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hX
        have hTri := T.dF_triangle t y₀ x
        rw [T.dF_comm y₀ x] at hTri
        have hh := mul_le_mul_of_nonneg_left hTri hε
        dsimp only [σ]
        linarith only [hh]
      _ = _ := by
        dsimp only [c]
        rw [mul_assoc (L * (s x)⁻¹), ← Real.exp_add, sub_eq_add_neg]
  have hGrad' (k ν : Fin 4) (t : Site (SequenceAverages.N0 T)) :
      ‖Dfw (a : ℂ) U ν (v k) t‖ ≤ s t * (G₀ * c) * Real.exp (-(σ * T.dF t y₀)) := by
    refine (hGrad k ν t).trans ?_
    calc
      _ = (s t * (s t)⁻¹) * (G₀ * Real.exp (-(ρ * T.dF t y₀))) := by
        rw [mul_inv_cancel₀ (hs t).ne', one_mul]
      _ = (s t * G₀) * ((s t)⁻¹ * Real.exp (-(ρ * T.dF t y₀))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (he t) (mul_nonneg (hs t).le hG₀)).trans_eq (by ring)
  have hVal' (k : Fin 4) (t : Site (SequenceAverages.N0 T)) :
      ‖v k t‖ ≤ a ^ 2 * ((T.L : ℝ) ^ T.toDomSeq.sc t) ^ 2 * (V₀ * c) *
        Real.exp (-(σ * T.dF t y₀)) := by
    refine (hVal k t).trans ?_
    calc
      _ = (s t * (s t)⁻¹) * (s t * V₀ * Real.exp (-(ρ * T.dF t y₀))) := by
        rw [mul_inv_cancel₀ (hs t).ne', one_mul]
      _ = (s t ^ 2 * V₀) * ((s t)⁻¹ * Real.exp (-(ρ * T.dF t y₀))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (he t) (mul_nonneg (sq_nonneg _) hV₀)).trans_eq (by
        dsimp only [s, vectorBlockSpacing, a]
        ring)
  have hk := vector_dirichlet_elliptic_bound_of_site_profiles_local hG hM hR hme heM hD U
    hM2 hML hRMS hn q hq hRMT hFine J μ x y₀ hx (mul_nonneg hV₀ hc) (mul_nonneg hG₀ hc)
    hω₀ hω hK hσ hC10 hC1 hC20 hC2 hlink hGrad' hVal' hP hQ
  refine hk.trans ?_
  let k₁ := 776 * max C1 3 * L + 3
  let k₂ := (1000 * C2 + 6000000 * max C1 3 ^ 2) * L ^ 2
  let B := 160 * k₁ * L ^ 2 * G₀ +
    (10 * k₂ * L ^ 4 + 504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * L ^ 3 + 768 * N * K ^ 2 * k₁ * L ^ 4) * V₀
  have hB : 0 ≤ B := by dsimp only [B, k₁, k₂]; positivity
  calc
    _ = (B / L ^ S.mM) * Real.exp (16 * L * σ) * (L * (s x)⁻¹) *
        Real.exp (-((σ - ε) * T.dF x y₀)) := by
      dsimp only [B, k₁, k₂, c, L]
      rw [show -((σ - ε) * T.dF x y₀) = ε * T.dF x y₀ + -(σ * T.dF x y₀) by ring, Real.exp_add]
      ring
    _ ≤ _ := by
      have hσρ : σ ≤ ρ := by dsimp only [σ]; linarith only [hε]
      have hDec := mul_le_mul_of_nonneg_right hσε (T.dF_nonneg x y₀)
      change (B / L ^ S.mM) * Real.exp (16 * L * σ) * (L * (s x)⁻¹) *
          Real.exp (-((σ - ε) * T.dF x y₀)) ≤
        (B / L ^ S.mM) * Real.exp (16 * L * ρ) * (L * (s x)⁻¹) *
          Real.exp (-(ρ / 2 * T.dF x y₀))
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr (neg_le_neg hDec)) (Real.exp_pos _).le (by positivity)
      gcongr

end WalkLocal
end CoreLean
