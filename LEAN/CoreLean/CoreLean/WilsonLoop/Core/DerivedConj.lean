module

public import CoreLean.WilsonLoop.Core.PairSpaceConj
public import CoreLean.WilsonLoop.Core.DerivedFamily
public import CoreLean.WilsonLoop.Core.TorusFamilyRegular
public import CoreLean.WilsonLoop.Core.RegularRealPart

@[expose] public section

/-!
# The class of the second family is closed under conjugation

Core (`BALABAN_CORE.tex`), `def:derived-terms`, `thm:step-density`. The conjugate of a pair of `𝔓_m(X)` is a pair of `𝔓_m(X)` with the same gauge field: the conjugate of a pair joined to
real pairs is joined (`JoinedToReal.conj`), and a representative passes to the conjugate pair (`pairSpaceRep_conj`). So the real part of a family of terms on the pairs of the constructions is
such a family.

* `conjPair`, `orbitOver_conj`: the class on the torus.
* `torusOver_conj`: the class on the lattice of the density.
* `RegularFamily.IsRegularAlong.realPart`: the real part of a family on a class which contains the conjugates of its pairs.
-/

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  WalkFamilies RetainedSmallField ConjAlgebra Cubes CubeGrid

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The conjugate pair `((𝐔^*)⁻¹, 𝐉^*)` on a set of the torus. -/
def conjPair {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S X) : RetainedSmallField.PairOn (N := N) S X :=
  (fun b => conjU (q.1 b), fun b => (q.2 b)ᴴ)

section Torus

variable [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

omit [NeZero N] in
/-- The conjugation commutes with the gauge transformations with values in `G`. -/
theorem conjPair_gauge {X : Set (Tor (ellT S.L S.mT))} {w : Site (SequenceAverages.N0 S) → GLN} (hw : ∀ x, w x ∈ G.carrier) (q : RetainedSmallField.PairOn (N := N) S X) :
    conjPair (gaugePair S w q) = gaugePair S w (conjPair q) := by
  have hu : ∀ x, conjU (w x) = w x := fun x => conjU_of_unitary (G.unitary _ (hw x))
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · show conjU (w _ * supportedConfigValue S _ q.1 _ _ * (w _)⁻¹) = w _ * supportedConfigValue S _ (fun b => conjU (q.1 b)) _ _ * (w _)⁻¹
    rw [configValue_on S _ b.2, configValue_on S _ b.2, conjU_mul, conjU_mul, conjU_inv, hu, hu]
  · show (Ad (w _) (formValue S X q.2 _ _))ᴴ = Ad (w _) (formValue S X (fun b => (q.2 b)ᴴ) _ _)
    rw [formValue_on S _ b.2, formValue_on S _ b.2, ← Ad_conjU, hu]

/-- **The conjugate of a pair of the class** is a pair of the class with the same gauge field. -/
theorem orbitOver_conj {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {m : ℕ} {α₀ α₁ : ℝ} {X : Set (Tor (ellT S.L S.mT))}
    (hrep : ∀ {q : RetainedSmallField.PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}, PairSpaceRep Q m X α₀ α₁ α₀ q U A' →
      PairSpaceRep Q m X α₀ α₁ α₀ (conjPair q) U fun b => (A' b)ᴴ)
    {p : RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N} (hp : p ∈ orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X) :
    (conjPair p.1, p.2) ∈ orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X := by
  obtain ⟨w, hw, P, F, hJ, h1, h2, h3, A', h4⟩ := hp
  obtain ⟨⟨P', F'⟩, hJ', -, -, -, a4, a5, a6⟩ := hJ.conj
  refine ⟨w, hw, P', F', hJ', ?_, fun b hb => ?_, ?_, fun b => (A' b)ᴴ, ?_⟩
  · show (gaugePair S w (conjPair p.1)).1 = _
    rw [← conjPair_gauge hw, a4]
    exact funext fun b => congrArg conjU (congrFun h1 b)
  · show (gaugePair S w (conjPair p.1)).2 b = _
    rw [← conjPair_gauge hw, a5]
    exact congrArg Matrix.conjTranspose (h2 b hb)
  · exact h3.trans (congrArg _ a6.symm)
  · show PairSpaceRep Q m X α₀ α₁ α₀ (gaugePair S w (conjPair p.1)) _ _
    rw [← conjPair_gauge hw]
    exact hrep h4

end Torus

/-- **The class on the lattice of the density** contains the conjugates of its pairs. -/
theorem torusOver_conj {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales C.eM he R} {j : ℕ} {hj : j ≤ C.k}
    {𝔒 : ∀ X : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), Set (RetainedSmallField.PairOn (N := N) D.toSeqDom X × SupportedConfig D.toSeqDom (fineSet D.toSeqDom X) N)}
    (h : ∀ X, ∀ p ∈ 𝔒 X, (conjPair p.1, p.2) ∈ 𝔒 X) (F : Finset (C.pi j hj).Idx) (p : PairOn N ((C.pi j hj).unionSites F) × Config N C.size) (hp : p ∈ torusOver D hj 𝔒 F) :
    (p.1.conj, p.2) ∈ torusOver D hj 𝔒 F :=
  h _ _ hp

/-- **The real part of a family of terms on the pairs of the constructions** is such a family with the same numbers, on a class which contains the conjugates of its pairs. -/
theorem RegularFamily.IsRegularAlong.realPart {n : ℕ} [NeZero n] {G : GaugeGroup N} {π c : CubeGrid n} {E : RegularFamily N π c} {𝔒 : PairSetsOver N π} {E₀ κ : ℝ}
    (h : E.IsRegularAlong G 𝔒 E₀ κ) (h𝔒 : ∀ X, ∀ p ∈ 𝔒 X, (p.1.conj, p.2) ∈ 𝔒 X) : E.realPart.IsRegularAlong G 𝔒 E₀ κ := by
  have ho : ∀ X, ∀ q ∈ overPairs 𝔒 X, q.conj ∈ overPairs 𝔒 X := fun X q ⟨U, hU⟩ => ⟨U, h𝔒 X _ hU⟩
  refine ⟨fun X hX z hz U φ h1 h2 h3 => ?_, fun X hX z hz q hq q' hq' he => ?_, fun X hX z hz q hq hqr w hw hq' => ?_, fun X hX z hz q hq => ?_,
    fun X hX hf u z hz z' hz' q U hq hq' => ?_, fun σ X hX z hz z' hz' q U hq hqr hq' => ?_⟩
  · have a1 := h.holomorphicAlong X hX z hz U φ h1 h2 h3
    have a2 := (h.holomorphicAlong X hX z hz U).conj φ h1 h2 fun v hv => ⟨h𝔒 X _ (h3 hv).1, (h3 hv).2⟩
    exact (a1.add a2).const_mul (1 / 2 : ℂ)
  · rw [realPart_apply, realPart_apply, h.interior_local X hX z hz q hq q' hq' he, h.interior_local X hX z hz _ (ho X q hq) _ (ho X q' hq') he.conj]
  · have a := h.gauge_invariant X hX z hz q hq hqr w hw hq'
    have b := h.gauge_invariant X hX z hz q.conj (ho X q hq) (hqr.conj_eq.symm ▸ hqr) w hw (PairOn.conj_gauge hw q ▸ ho X _ hq')
    rw [realPart_apply, realPart_apply, PairOn.conj_gauge hw, a, b]
  · have a1 := h.norm_le X hX z hz q hq
    have a2 := h.norm_le X hX z hz _ (ho X q hq)
    have a3 : ‖E X q z + star (E X q.conj z)‖ ≤ ‖E X q z‖ + ‖E X q.conj z‖ := (norm_add_le _ _).trans_eq (by rw [norm_star])
    rw [realPart_apply, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith only [a1, a2, a3]
  · have a := h.translationCovariant X hX hf u z hz z' hz' q U hq hq'
    have b := h.translationCovariant X hX hf u z hz z' hz' q.conj U (h𝔒 X _ hq) (h𝔒 _ _ hq')
    exact congrArg₂ (fun a b : ℂ => 1 / 2 * (a + star b)) a b
  · have e := PairOn.conj_transport (π.liftSymm (.coordPerm σ)) (π.unionSites_image_site _ X) q
    have a := h.permutationCovariant σ X hX z hz z' hz' q U hq hqr hq'
    have b := h.permutationCovariant σ X hX z hz z' hz' q.conj U (h𝔒 X _ hq) (hqr.conj_eq.symm ▸ hqr) (e ▸ h𝔒 _ _ hq')
    refine congrArg₂ (fun a b : ℂ => 1 / 2 * (a + star b)) a ?_
    exact (congrArg (fun p => E _ p z') e).trans b

end CoreLean.WilsonLoop

end
