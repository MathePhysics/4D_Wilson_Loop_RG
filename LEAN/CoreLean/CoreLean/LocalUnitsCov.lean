module

public import CoreLean.LocalUnitsHoloV2

@[expose] public section

/-! # `lem:local-units`(iii): the covariance of the units

BALABAN_CORE.tex, l. 10044: the terms are "covariant, by the part (iii) of that theorem, … and, for complex gauge
transformations which map an admissible pair to an admissible pair, by the argument of the paragraph before
`eq:background-covariance`". Here the units are covariant given the covariance of the operators they are built from:

* `current_gauge`, `HL_AdF1`: the current and the multiplication by `h_□` commute with `Ad_u`;
* `unitU_cov`: `𝒰_□(U^u)(Ad_u𝔰) = Ad_u𝒰_□(U)𝔰` if `G_□(U^u)Ad_u = Ad_uG_□(U)`;
* `unitV_cov`: `𝒱_□(U^u)(Ad_u𝔰) = Ad_u𝒱_□(U)𝔰` if moreover `Asop` is covariant at the bonds whose stencil meets
  `{h_□ ≠ 0}` and `(DPD^*)_□` at the bonds where `h_□ ≠ 0`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **The current is covariant**: `f(U^u; Ad_u𝔰) = Ad_uf(U; 𝔰)`. -/
lemma current_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) :
    landauDivergenceCurrent (U.gauge u) (AdF2 u K) (AdF0 u ψ) (AdF1 u p) =
      AdF1 u (landauDivergenceCurrent U K ψ p) := by
  show Ds2 (PairConcrete.aC S) (U.gauge u) (AdF2 u K) + D0 (PairConcrete.aC S) (U.gauge u) (AdF0 u ψ) + AdF1 u p =
    AdF1 u (Ds2 (PairConcrete.aC S) U K + D0 (PairConcrete.aC S) U ψ + p)
  rw [Ds2_gauge, D0_gauge]
  funext μ x
  simp only [AdF1, Pi.add_apply, Ad_add]

omit [NeZero N] in
/-- **The multiplication by a real function commutes with `Ad_u`.** -/
lemma HL_AdF1 {n : ℕ} (h : Site n → ℝ) (u : Site n → GLN) (A : Form1 N n) :
    HL h (AdF1 u A) = AdF1 u (HL h A) := by
  funext μ x
  show ((h x : ℝ) : ℂ) • Ad (u x) (A μ x) = Ad (u x) (((h x : ℝ) : ℂ) • A μ x)
  rw [Ad_smul]

/-- **`h_□f_𝔰` is covariant.** -/
lemma HL_fSource_gauge (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (β : ℝ)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    HL (hWDir S hM hR hD q) (fSource (U.gauge u) ((divKind (N := N) (S := S) β).act u s)) =
      AdF1 u (HL (hWDir S hM hR hD q) (fSource U s)) := by
  obtain ⟨K, ψ, p⟩ := s
  have e : (divKind (N := N) (S := S) β).act u (K, ψ, p) = (AdF2 u K, AdF0 u ψ, AdF1 u p) := rfl
  rw [e, fSource_eq, fSource_eq, current_gauge, HL_AdF1]

include hme heM in
/-- **(W2), covariance of `𝒰_□`**, given the covariance of `G_□`. -/
theorem unitU_cov {G : GaugeGroup N} (hG : G.LieInput) (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (β : ℝ)
    (hGcov : ∀ A : Form1 N (SequenceAverages.N0 S), vectorCubeGreen hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) =
      AdF1 u (vectorCubeGreen hM hR hme heM hD hG U q A))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    unitU (hD := hD) hme heM hG q (U.gauge u) ((divKind (N := N) (S := S) β).act u s) =
      (fieldKind1 (N := N) (S := S) β).act u (unitU (hD := hD) hme heM hG q U s) := by
  show HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG (U.gauge u) q
      (HL (hWDir S hM hR hD q) (fSource (U.gauge u) ((divKind (N := N) (S := S) β).act u s)))) =
    AdF1 u (HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG U q
      (HL (hWDir S hM hR hD q) (fSource U s))))
  rw [HL_fSource_gauge hD q U u β s, hGcov, HL_AdF1]

include hme heM in
/-- **(W2), covariance of `𝒱_□`**, given the covariance of `G_□`, of `Asop` at the bonds whose stencil meets
`{h_□ ≠ 0}`, and of `(DPD^*)_□` at the bonds where `h_□ ≠ 0`. -/
theorem unitV_cov {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (β : ℝ)
    (hGcov : ∀ A : Form1 N (SequenceAverages.N0 S), vectorCubeGreen hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) =
      AdF1 u (vectorCubeGreen hM hR hme heM hD hG U q A))
    (hAcov : ∀ (A : Form1 N (SequenceAverages.N0 S)) μ x,
      (∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0) →
      WalkLocal.Asop S hG (U.gauge u) (AdF1 u A) μ x = Ad (u x) (WalkLocal.Asop S hG U A μ x))
    (hPcov : ∀ (A : Form1 N (SequenceAverages.N0 S)) μ x, hWDir S hM hR hD q x ≠ 0 →
      vectorCubeProjectionPart hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) μ x =
        Ad (u x) (vectorCubeProjectionPart hM hR hme heM hD hG U q A μ x))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    unitV (hD := hD) hme heM hG q (U.gauge u) ((divKind (N := N) (S := S) β).act u s) =
      (sourceKind1 (N := N) (S := S)).act u (unitV (hD := hD) hme heM hG q U s) := by
  have hAd0 : ∀ x, Ad (u x) (0 : Mat) = 0 := fun x => by simpa using Ad_smul (u x) (0 : ℂ) (0 : Mat)
  funext μ x
  show _ = Ad (u x) (unitV (hD := hD) hme heM hG q U s μ x)
  by_cases hb : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
  swap
  · rw [unitV_out hme heM hD hG q _ _ μ x hb, unitV_out hme heM hD hG q _ _ μ x hb, hAd0]
  rw [unitV_apply hme heM hD hG q _ _ μ x hb, unitV_apply hme heM hD hG q _ _ μ x hb,
    HL_fSource_gauge hD q U u β s, hGcov]
  generalize vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) (fSource U s)) = w
  -- the commutator
  have hK : retainedVectorCommutator hG (U.gauge u) (hWDir S hM hR hD q) (AdF1 u w) μ x =
      Ad (u x) (retainedVectorCommutator hG U (hWDir S hM hR hD q) w μ x) := by
    by_cases ha : ∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0
    · show ((hWDir S hM hR hD q x : ℝ) : ℂ) • WalkLocal.Asop S hG (U.gauge u) (AdF1 u w) μ x -
          WalkLocal.Asop S hG (U.gauge u) (HL (hWDir S hM hR hD q) (AdF1 u w)) μ x =
        Ad (u x) (((hWDir S hM hR hD q x : ℝ) : ℂ) • WalkLocal.Asop S hG U w μ x -
          WalkLocal.Asop S hG U (HL (hWDir S hM hR hD q) w) μ x)
      rw [HL_AdF1, hAcov w μ x ha, hAcov _ μ x ha, Ad_sub, Ad_smul]
    · have h0 : ∀ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z = 0 :=
        fun z hz => not_not.mp fun hh => ha ⟨z, hz, hh⟩
      rw [retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS (hn_of_mM S hmM) _ _ μ x h0,
        retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS (hn_of_mM S hmM) _ _ μ x h0, hAd0]
  -- the projection part
  have hP : ((hWDir S hM hR hD q x : ℝ) : ℂ) •
      vectorCubeProjectionPart hM hR hme heM hD hG (U.gauge u) q (AdF1 u w) μ x =
      Ad (u x) (((hWDir S hM hR hD q x : ℝ) : ℂ) • vectorCubeProjectionPart hM hR hme heM hD hG U q w μ x) := by
    by_cases h0 : hWDir S hM hR hD q x = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul, hAd0]
    · rw [hPcov w μ x h0, Ad_smul]
  rw [hK, hP, Ad_sub]

end WalkFamilies
end CoreLean

end
