module

public import CoreLean.ParamZ

@[expose] public section

/-!
# The operators with parameters as maps into the space of `Z(σ)`

`prop:parameter-field`(ii): the operators with parameters `H(s)`, `H₀(s)` and `G̃(s)` take values in `𝔤^c` which
vanish off the bonds of `Z(σ)`, so they are maps into the space `Space[hG, Z(σ)] = π_{Z(σ)}(1-forms)` of
`prop:triple-set`. A term with `s_ι ≠ 0` has `X(ω_ι) ⊆ Y(σ)` (`lem:walk-expansion-parameters`(ii)); its values are
values in `𝔤^c` (F593) and vanish off the sites of `□̃⁰` of its first cube, whose bonds are bonds of `Z(σ)`
(`walk_first_bonds`); a term with `s_ι = 0` vanishes.
* `opParamL` (linear when the series converge), `extRowsL`, `opParam_space`, `fSource_zero_zero`,
  `opParam_compress`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The operator with parameters as a linear map**, when its series converges at every argument. -/
def opParamL {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {I : Type*} (m n : ℕ) (Yc : Set Torus) (ω : I → RWalk hD RW)
    (K : I → Quad S N → E₁ →L[ℂ] E₂) (s : Torus → ℂ) (Φ : Quad S N)
    (hs : ∀ f, Summable fun ι => walkParam m n Yc s (ω ι) • K ι Φ f) : E₁ →ₗ[ℂ] E₂ where
  toFun := opParam m n Yc ω K s Φ
  map_add' f g := by
    unfold opParam
    simp only [map_add, smul_add]
    exact (hs f).tsum_add (hs g)
  map_smul' c f := by
    unfold opParam
    rw [show (fun ι => walkParam m n Yc s (ω ι) • K ι Φ (c • f)) =
        fun ι => c • (walkParam m n Yc s (ω ι) • K ι Φ f) from funext fun ι => by rw [map_smul, smul_comm],
      (hs f).tsum_const_smul c]
    rfl

omit [NeZero N] in
lemma opParamL_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {I : Type*} (m n : ℕ) (Yc : Set Torus) (ω : I → RWalk hD RW)
    (K : I → Quad S N → E₁ →L[ℂ] E₂) (s : Torus → ℂ) (Φ : Quad S N)
    (hs : ∀ f, Summable fun ι => walkParam m n Yc s (ω ι) • K ι Φ f) (f : E₁) :
    opParamL m n Yc ω K s Φ hs f = opParam m n Yc ω K s Φ f := rfl

omit [NeZero N] in
/-- The extension by `0` of the functions on the rows of `Z`, as a linear map. -/
def extRowsL (Z : Set Torus) : (retainedTripleSetRows (S := S) Z → Mat) →ₗ[ℂ] (LBond S → Mat) where
  toFun := extRows Z
  map_add' ν ν' := by
    funext c
    by_cases h : c ∈ retainedTripleSetRows (S := S) Z <;> simp [extRows, h]
  map_smul' a ν := by
    funext c
    by_cases h : c ∈ retainedTripleSetRows (S := S) Z <;> simp [extRows, h]

/-- **The values of an operator with parameters lie in the space of `Z(σ)`**: they are fixed by `π_{Z(σ)}`. -/
lemma opParam_space {G : GaugeGroup N} (hG : G.LieInput) (hM3 : 3 ≤ S.mM) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {I : Type*} {m n : ℕ} {Yc : Set Torus} {σ : Set Torus} {ω : I → RWalk hD RW}
    {K : I → Quad S N → E →L[ℂ] Form1 N (SequenceAverages.N0 S)} (hK : LieValued G K)
    (hV : ∀ i Φ f μ x, x ∉ enl (ω i).first.1 0 → K i Φ f μ x = 0) (hr : ∀ i, (ω i).first.2 = 0) {s : Torus → ℂ}
    (hX : ∀ ι, walkParam m n Yc s (ω ι) ≠ 0 → (ω ι).X ⊆ YSigma (S := S) m n Yc σ) (Φ : Quad S N) (f : E) :
    piF1 hG (S.ef ⁻¹' ZSigma hD m n Yc σ) (opParam m n Yc ω K s Φ f) = opParam m n Yc ω K s Φ f := by
  funext μ x
  show (bondsOf (S.ef ⁻¹' ZSigma hD m n Yc σ) μ).indicator
    (fun x => piProj hG (opParam m n Yc ω K s Φ f μ x)) x = opParam m n Yc ω K s Φ f μ x
  by_cases hb : x ∈ bondsOf (S.ef ⁻¹' ZSigma hD m n Yc σ) μ
  · rw [Set.indicator_of_mem hb]
    exact proj_of_mem hG (opParam_lie hG m n Yc ω hK s Φ f μ x)
  · rw [Set.indicator_of_notMem hb]
    have hz : ∀ ι, (walkParam m n Yc s (ω ι) • K ι Φ f) μ x = 0 := fun ι => by
      by_cases h0 : walkParam m n Yc s (ω ι) = 0
      · simp [h0]
      · have h := hV ι Φ f μ x (fun hx => hb (walk_first_bonds hM3 (ω ι) (hr ι) (hX ι h0) μ hx))
        simp [h]
    unfold opParam
    by_cases hs : Summable fun ι => walkParam m n Yc s (ω ι) • K ι Φ f
    · rw [Pi.tsum_apply hs, Pi.tsum_apply (Pi.summable.1 hs μ)]
      simp [hz]
    · rw [tsum_eq_zero_of_not_summable hs]
      rfl

omit [NeZero N] in
/-- The current of the source `(0, 0, g)` is `g`. -/
lemma fSource_zero_zero (U : Config N (SequenceAverages.N0 S)) (g : Form1 N (SequenceAverages.N0 S)) :
    fSource U (0, 0, g) = g := by
  simp [fSource]

/-- **The Green operator with parameters reads the compressed current**: for a family of the form
`K_ι = K'_ι ∘ (𝔰 ↦ f_𝔰)` whose factors absorb `π_Ω` when the bonds at `□̃⁰` of the last cube are bonds of `Ω`, with
last radius `0` and `X(ω_ι) ⊆ Y(σ)` for `s_ι ≠ 0`, `G̃(s)(0, 0, π_{Z(σ)}f_𝔰) = G̃(s)𝔰`. -/
lemma opParam_compress {G : GaugeGroup N} (hG : G.LieInput) (hM3 : 3 ≤ S.mM) {I : Type*} {m n : ℕ}
    {Yc : Set Torus} {σ : Set Torus} {ω : I → RWalk hD RW}
    {K : I → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {K' : I → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    (hfac : ∀ i Φ, K i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U)))
    (habs : ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))), (∀ μ x, x ∈ enl (ω i).last.1 0 → x ∈ bondsOf Ω μ) →
      (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)
    (hl : ∀ i, (ω i).last.2 = 0) {s : Torus → ℂ}
    (hX : ∀ ι, walkParam m n Yc s (ω ι) ≠ 0 → (ω ι).X ⊆ YSigma (S := S) m n Yc σ) (Φ : Quad S N)
    (𝔰 : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    opParam m n Yc ω K s Φ (0, 0, piF1 hG (S.ef ⁻¹' ZSigma hD m n Yc σ) (fSource Φ.U 𝔰)) =
      opParam m n Yc ω K s Φ 𝔰 := by
  unfold opParam
  refine tsum_congr fun ι => ?_
  by_cases h0 : walkParam m n Yc s (ω ι) = 0
  · rw [h0, zero_smul, zero_smul]
  · congr 1
    have ha := habs ι Φ _ fun μ x hx => walk_last_bonds hM3 (ω ι) (hl ι) (hX ι h0) μ hx
    rw [hfac]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', fSource_zero_zero]
    exact congrArg (fun T : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) =>
      T (fSource Φ.U 𝔰)) ha

end WalkFamilies
end CoreLean

end
