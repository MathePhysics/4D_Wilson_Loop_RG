import CoreLean.DomainPair8
import CoreLean.NearTheta
import CoreLean.NearZoneDerived
import CoreLean.LP4x

/-! # `lem:domain-pair`(iv): the tools of the bounds of the derived minimiser

BALABAN_CORE.tex (`959793639893`), proof of `lem:domain-pair`(iv), "the bounds of the derived minimiser": "The
configuration `(𝐔^Y)^{w_B} = U_{n+1,Y}(𝐔; U)` is in the axial gauge of `U₀`, hence in the axial gauge … The
transformation `x ↦ w_B(y)^{−1}w_B(x)` of the block therefore satisfies the recursion of `g` and equals `id` at `y`, so
that `g(x) = w_B(y)^{−1}w_B(x)` … The plaquettes and the current of `𝐔_□ = (𝐔^Y)^g` at the plaquettes and the bonds of
`□^{∼3}` are the conjugates of those of `𝐔^Y`".

* `admissibleWith_chain_axial`: at a base `U₀` in the axial gauge, the transformation `u` of `def:transports`
  (`principalAdmissibleTransformation`, any logarithm) satisfies `u(x) = u(y)W(y, x)` along the chain of a determining
  block, the transports of the averages of `U₀` being `id` (`admissibleTransformationWith_chainRecursion`); hence
  `W(y, x) = u(y)^{−1}u(x)` (`blockChainTransport_eq_axial`), the form of `blockChainTransport_eq_admissible` at an
  axial base.
* `minimalSeq_univ`: the minimal sequences of a set for `univSeq S n` and for `S` are equal (`minimalDomain_univSeq`).
* `minimal_orbit_transport`: minimality and the orbit clause on the reblocked sequence carry over along an equality of
  sequences.
* `gauge_bounds_tildeNeg_loc`: `gauge_bounds_tildeNeg_K` with the bound of `‖g‖‖g^{−1}‖` at the sites of `X^{∼−2}`
  only, the only sites the proof reads. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  StepCubes Transports RetainedAxialRepresentative SupportCont RetainedInteriorParentChain
  RetainedChainTransport RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- **`u(x) = u(y)W(y, x)` at a base in the axial gauge** along the chain of a determining block. -/
theorem admissibleWith_chain_axial (S : SeqDom) (log : GLN → Mat) (U₀ F : Cfg[S]) (hAx : IsAxialGauge S U₀)
    (p : BPt S) :
    ∀ r (m : ℕ) (z : Level[S,m]) (hz : levelPoint S m z ∈ S.Δy p.val) (hmr : m + r = p.val.1),
      admissibleTransformationWith S .mean log U₀ F (liftSite[S] m z) =
        admissibleTransformationWith S .mean log U₀ F (liftSite[S] p.val.1 (crd S p.val.1 p.val.2)) *
        chainTransport S .mean F m z r (hmr ▸ p.property.1) := by
  intro r
  induction r with
  | zero =>
    intro m z hz hmr
    have hm : m = p.val.1 := by omega
    subst hm
    rw [at_top_eq_centre S p z hz]
    exact (mul_one _).symm
  | succ r ih =>
    intro m z hz hmr
    have hlt : m < p.val.1 := by omega
    have hjk := hlt.trans_le p.property.1
    have hpar := parent_mem_determining_block S p hlt z hz
    have hz' := parentCoordinate_eq_ofs S hjk z
    have H := admissibleTransformationWith_chainRecursion S .mean log U₀ F p hlt (parent S m z) hpar
      (parentCoordinate S m z)
    simp only at H
    have hb1 : blockTransport .mean (averaged S U₀ m) (embedSite[S] m (parent S m z)) (hS S)
        (parentCoordinate S m z) = 1 := hAx p m hlt (parent S m z) hpar (parentCoordinate S m z)
    rw [hb1, _root_.inv_one, one_mul, ← hz'] at H
    rw [H, ih (m + 1) (parent S m z) hpar (by omega), chainTransport_peel S .mean F m z r, mul_assoc]
    unfold parentCoordinate
    rw [dif_pos hjk]
    rfl

/-- **`W(y, x) = u(y)^{−1}u(x)`** at a base in the axial gauge, `y` the centre of the determining block of `x`. -/
theorem blockChainTransport_eq_axial (S : SeqDom) (log : GLN → Mat) (U₀ F : Cfg[S]) (hAx : IsAxialGauge S U₀)
    (x : Fine[S]) :
    blockChainTransport S F x =
      (admissibleTransformationWith S .mean log U₀ F
        (liftSite[S] (determiningBlockOfFine S x).val.1
          (crd S (determiningBlockOfFine S x).val.1 (determiningBlockOfFine S x).val.2)))⁻¹ *
      admissibleTransformationWith S .mean log U₀ F x := by
  have h := admissibleWith_chain_axial S log U₀ F hAx (determiningBlockOfFine S x) _ 0 x
    (mem_determiningBlockOfFine S x) (Nat.zero_add _)
  have e : liftSite[S] 0 x = x := rfl
  rw [e] at h
  rw [h, ← mul_assoc, inv_mul_cancel, one_mul]
  rfl

/-- **The minimal sequences of a set for `univSeq S n` and for `S` are equal.** -/
theorem minimalSeq_univ (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k) (m₁ mc : ℕ) (X : Set (Tor (ellT S.L S.mT)))
    (l : ℕ) (hl : l ≤ S.k) (hmc : mc ≤ S.mT) :
    minimalSeq (univSeq S n hn) m₁ mc X l hl hmc = minimalSeq S m₁ mc X l hl hmc := by
  unfold minimalSeq
  congr 1
  funext i
  rw [minimalDomain_univSeq S n hn m₁ mc X i]
  rfl

/-- **Minimality and the orbit clause carry over along an equality of sequences.** -/
theorem minimal_orbit_transport {hG : G.LieInput} {T₁ T₂ : SeqDom} (h : T₁ = T₂)
    {P₁ : DerivedConstants hG T₁.L} {P₂ : DerivedConstants hG T₂.L} (hP : HEq P₁ P₂)
    {hm₁ : P₁.m₁ ≤ T₁.mM} {hm₂ : P₂.m₁ ≤ T₂.mM}
    {X₁ : Set (Tor (ellT T₁.L T₁.mT))} {X₂ : Set (Tor (ellT T₂.L T₂.mT))} (hX : HEq X₁ X₂)
    {C₁ : Config N (SequenceAverages.N0 (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)))}
    {C₂ : Config N (SequenceAverages.N0 (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)))}
    (hC : HEq C₁ C₂) (a α : ℝ)
    (h₁ : SupportedMinimalField (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)) hG
        (SeqDom.ef (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' X₁) a
        (layerData (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)) C₁)
        (restrictSupport (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁))
          (SeqDom.ef (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' X₁) C₁) ∧
      RetainedSupportedMinimalOrbitAt hG (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁))
        (SeqDom.ef (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' X₁)
        (layerData (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)) C₁) a α) :
    SupportedMinimalField (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)) hG
        (SeqDom.ef (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)) ⁻¹' X₂) a
        (layerData (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)) C₂)
        (restrictSupport (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂))
          (SeqDom.ef (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)) ⁻¹' X₂) C₂) ∧
      RetainedSupportedMinimalOrbitAt hG (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂))
        (SeqDom.ef (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)) ⁻¹' X₂)
        (layerData (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)) C₂) a α := by
  subst h
  cases eq_of_heq hP
  cases eq_of_heq hX
  cases eq_of_heq hC
  exact h₁

/-- **`gauge_bounds_tildeNeg_K` with the bound of `‖g‖‖g^{−1}‖` on `X^{∼−2}` only.** -/
theorem gauge_bounds_tildeNeg_loc {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k)
    (hmM : 1 ≤ S.mM) (X : Set (Tor (ellT S.L S.mT))) (W₀ V : Config N (SequenceAverages.N0 S))
    (g : Site (SequenceAverages.N0 S) → Matˣ) (hgc : ∀ x, g x ∈ G.complexified) {K : ℝ}
    (hK : ∀ x ∈ fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X),
      ‖((g x : Matˣ) : Mat)‖ * ‖(((g x)⁻¹ : Matˣ) : Mat)‖ ≤ K)
    (hW : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → W₀ μ x = (V.gauge g) μ x) :
    (∀ μ ν x, PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X)) μ ν x →
      PlaqIn (fineSet S X) μ ν x ∧ hs ((plaq W₀ μ ν x : Mat) - 1) ≤ K * hs ((plaq V μ ν x : Mat) - 1)) ∧
    (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X)) μ →
      IsInteriorBond S (fineSet S X) μ x ∧
      ‖current (aC S) hG W₀ μ x‖ ≤ K * ‖current (aC S) hG V μ x‖) := by
  have hsM := gridSide_pos S S.mM n
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hsub : ∀ y : Site (SequenceAverages.N0 S), y ∈ fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X) →
      y ∈ fineSet S X := fun y hy =>
    tildeNeg_subset S hsM hM0 hp X (tilde_tildeNeg_two S hsM hM0 hp X (Or.inl hy))
  refine ⟨fun μ ν x hP => ?_, fun μ x hx => ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hP
    have hPX : PlaqIn (fineSet S X) μ ν x := ⟨hsub _ h0, hsub _ h1, hsub _ h2, hsub _ h3⟩
    refine ⟨hPX, ?_⟩
    obtain ⟨k0, k1, k2, k3⟩ := hPX
    have hν3 : x + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
    have e : plaq W₀ μ ν x = plaq (V.gauge g) μ ν x :=
      SmallPlaquettes.plaq_congr _ _ μ ν x (hW μ x ⟨k0, k1⟩) (hW ν _ ⟨k1, k3⟩) (hW μ _ ⟨k2, hν3⟩) (hW ν x ⟨k0, k2⟩)
    rw [e]
    exact (hs_plaq_gauge_le V g μ ν x).trans (mul_le_mul_of_nonneg_right (hK x h0) (hs_nonneg _))
  · have hint := interior_of_tildeNeg_two S hnk hmM X μ x hx
    refine ⟨hint, ?_⟩
    have hsix := six_of_interior (U₁ := W₀) (U₂ := V.gauge g) hW hint
    rw [current_local (aC S) hG W₀ (V.gauge g) μ x hsix]
    exact (norm_current_gauge_le (aC S) hG V hgc μ x).trans
      (mul_le_mul_of_nonneg_right (hK x hx.1) (norm_nonneg _))

end RetainedSmallField
end CoreLean

end
