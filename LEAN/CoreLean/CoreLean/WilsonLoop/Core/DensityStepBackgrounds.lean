module

public import CoreLean.WilsonLoop.Core.StepNewFamily
public import CoreLean.WilsonLoop.Core.StepArgBounds

@[expose] public section

/-!
# The backgrounds of a family of steps as arguments of a new term

Core (`BALABAN_CORE.tex`), `thm:step-density`: the backgrounds of the steps with the boundary fields of the density have the bounds of a step with room, on the zones of a new term, and the
conditions of the old terms hold near them. This is the hypothesis on the backgrounds in the theorems on the seven terms of the numbers `P(X)`.

* `HasPart.of_boundedArgs`: parts on the set of the arguments with the bounds of the step.
* `HistoryTests.BoundaryChangeStep.stepBg_ofBackgrounds`: **the theorem on the backgrounds.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {c : DensityConstants C G}

/-- **A part on the set of the arguments with the bounds of the step** is a part on the set with the original conditions, and on the set with stronger conditions. -/
theorem HasPart.of_boundedArgs {hG : G.LieInput} (hGc : IsClosed G.mats) {S : SeqDom} {j : ℕ} {P Ω : Type*} {Y W An : Finset (Site (SequenceAverages.N0 S))} {Yt Ys : Set (Tor (ellT S.L S.mT))}
    {βd t n' γ₀ θ g φ₁ φ₂ : ℝ} {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {δ : Fin j → ℝ} {i : Fin j} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S))} {𝒬 : Set (PairOn N Y)}
    {𝒟 𝒟' : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j)} {F : Ω → ScaleForms N (SequenceAverages.N0 S)} {p : Ω → P}
    {s : Ω → BdArgs N (SequenceAverages.N0 S) j Y} {free : Prop} {z : Ω → ℂ} {b : ℝ}
    (h : HasPart G W Rb An (stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 (boundedArgs hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟)) F p s free z b)
    (h𝒟 : ∀ F p, 𝒟' F p ⊆ 𝒟 F p) : HasPart G W Rb An (stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟') F p s free z b :=
  h.mono_set fun F p s hs => (stepSet_eq_boundedArgs (𝒟 := 𝒟) hGc).subset ⟨hs.1, stepOpen_mono (h𝒟 F p) hs.2⟩

namespace HistoryTests.BoundaryChangeStep

set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => t.label.step σ S.hLR
set_option quotPrecheck false in
set_option hygiene false in
local notation "eN" => (t.label.step σ S.hLR).toDomainSeq.size_eq_N0
set_option quotPrecheck false in
set_option hygiene false in
local notation "ρc" => BoundaryRadii.mk c.rotationRadius 1 c.boundaryFieldRadius
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sbn" => (t.formation.step hk σ S.hLR).boundaryBonds
set_option quotPrecheck false in
set_option hygiene false in
local notation "adn" => fun X => (ℓn).anchorRotations N (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter 0 X)) fun m => 1 * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)

/-- **The backgrounds of a family of steps with the boundary fields of a density** satisfy the hypothesis `StepBg` on the zones of a new term, with the conditions `𝒟₀` of the old terms together
with the bounds of the step. The backgrounds are joined pairs with trivial forms (`hbg`) and regular on the support with its margin (`hreg`). -/
theorem stepBg_ofBackgrounds {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} (hj : n + 1 ≤ S.seqDom.k) (h28 : 28 ≤ C.L) (hle : G.carrier ≤ G.complexified)
    {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} (hρ : ρ.IsValid N C.L) (hRM : 3 * (C.L : ℝ) ≤ ((S.seqDom.R * C.L ^ C.eM : ℕ) : ℝ))
    {τ : ℕ → ℝ} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))} (h𝔉c : ∀ fl ∈ 𝔉, cutForms (n + 1) fl ∈ 𝔉) {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx}
    -- the numbers
    {Λ : Finset (C.r (n + 1) hk).Idx} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {θ' t₀ ν₁ γ₀ ε g φ₁ φ₂ : ℝ}
    (hθ' : 0 < θ') (hε : 0 < ε) (hτ : ∀ l ≤ n + 1, τ l ≤ t₀) (hν : ∀ l ≤ n + 1, ρ.ρ₁ l ≤ ν₁) (hγ₀ : ∀ l ≤ n + 1, ρ.ρ₀ l / ρ.CJ ≤ γ₀) (htγ : t₀ ≤ γ₀) (hrb : (ρc).IsValid (n + 1))
    (hδ : 2 * c.boundaryFieldRadius (n + 1) ≤ 1 / 32) {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))}
    (h𝔉 : ∀ fl ∈ 𝔉, (∀ l μ x, fl l μ x ∈ G.lie) → StepOuter G g φ₁ φ₂ (Fin.last n) (S.outerRecs Λ hmw hC (Fin.last n)) Nb (cutForms (n + 1) fl))
    -- the conditions of the old terms
    {𝒟₀ : Finset (C.pi (n + 1) hk).Idx → ScaleForms N (SequenceAverages.N0 S.seqDom) → t.Pending → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
    (hgood : ∀ {X : Finset (C.pi (n + 1) hk).Idx} {fl : ScaleForms N (SequenceAverages.N0 S.seqDom)}, fl ∈ 𝔉 → (∀ l μ x, fl l μ x ∈ G.lie) → ∀ {p : t.Pending} {P : PairData D₀.toSeqDom N}
        {F : BaseForms N D₀.toSeqDom}, JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F) → P.IsSeparated → P.j = n + 1 → (∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) →
        P.X = C.toScales.toTorus (S.termSet k X) → IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin k X) P.U →
      ∀ {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {ad : Set (Site (SequenceAverages.N0 S.seqDom) → GLN)},
      (∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
        (∃ A ∈ (ℓn).boundaryFieldReach (n + 1) hk 0 k X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) → (μ, x.cast eN) ∈ Rb l) →
      (∀ l, Rb l ⊆ Sb (l + 1)) → (∀ r ∈ ad, (fun x : Site C.size => r (x.cast eN)) ∈ (adn) X) →
      IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
        (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (𝒟₀ X fl p) (S.termSites k X) S.labelSites Rb (S.fieldZone k X) (S.formZone k X) t₀ ν₁ γ₀
        (fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) ρc Sb ad P F)
    -- the backgrounds of the steps
    {Ωs : Type*} {F : Ωs → ScaleForms N C.size} {p : Ωs → t.Pending} {U : Ωs → Config N C.size} {hb : Ωs → Fin (n + 1) → Form1 N C.size} (hF : ∀ ω i μ x, F ω i μ x ∈ G.lie)
    (hF𝔉 : ∀ ω, (fun l => Form1.cast eN (F ω l)) ∈ 𝔉) (hU : ∀ ω μ x, U ω μ x ∈ G.carrier) (hbl : ∀ ω i μ x, hb ω i μ x ∈ G.lie) (hbb : ∀ ω, IsBoundaryField G ρc (n + 1) Sbn (hb ω))
    (hboff : ∀ ω (l : Fin (n + 1)) μ x, (μ, x) ∉ Sbn ((l : ℕ) + 1) → hb ω l μ x = 0)
    (hbg : ∀ ω, ∃ (P : PairData D₀.toSeqDom N) (F' : BaseForms N D₀.toSeqDom), JoinedToReal G (formedSet Q ρ 𝓡 .strict) (P, F') ∧ P.j = n + 1 ∧ (∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) ∧
      C.toScales.toTorus (ℓn).support ⊆ P.X ∧ P.Ub = Config.cast eN (U ω) ∧ P.J = _root_.CoreLean.current (aC S.seqDom) hG (Config.cast eN (U ω)) ∧ P.U = Config.cast eN (U ω) ∧ ∀ μ y, F'.A μ y = 0)
    (hreg : ∀ ω, IsRegularIn hG S.seqDom τ (n + 1) S.seqDom.Ω (latSupport S.seqDom (Site.cast eN '' ((ℓn).supportPlus : Set (Site C.size)))) (Config.cast eN (U ω))) :
    StepBg hG S.seqDom (S.fieldZone k X) (S.formZone k X) Q.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' (S.outerRecs Λ hmw hC) (fun l => 2 * c.boundaryFieldRadius (l + 1)) g φ₁ φ₂ (Fin.last n) Nb
      (boundedArgs hG S.seqDom (S.fieldZone k X) (S.formZone k X) Q.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' (S.outerRecs Λ hmw hC) (fun l => 2 * c.boundaryFieldRadius (l + 1)) g φ₁ φ₂ (Fin.last n) Nb (𝒟₀ X))
      (fun ω l => Form1.cast eN (cutForms (n + 1) (F ω) l)) p (fun ω => Config.cast eN (U ω)) (fun ω i => Form1.cast eN (hb ω i)) := by
  have hν0 : 0 ≤ ν₁ := (hρ.ρ₁_nonneg 0).trans (hν 0 (Nat.zero_le _))
  have hγ0 : 0 ≤ γ₀ := (div_nonneg (hρ.ρ₀_nonneg 0) (zero_le_one.trans hρ.one_le_CJ)).trans (hγ₀ 0 (Nat.zero_le _))
  have hU' : ∀ ω μ x, Config.cast eN (U ω) μ x ∈ G.carrier := fun ω μ x => by
    obtain ⟨y, rfl⟩ := exists_cast_eq (ℓn).toDomainSeq x
    rw [Config.cast_apply_cast]
    exact hU ω μ y
  have hF' : ∀ ω l μ x, Form1.cast eN (F ω l) μ x ∈ G.lie := fun ω l μ x => by
    obtain ⟨y, rfl⟩ := exists_cast_eq (ℓn).toDomainSeq x
    rw [Form1.cast_apply_cast]
    exact hF ω l μ y
  have hr : ∀ ω, IsRegularIn hG S.seqDom τ (n + 1) S.seqDom.Ω (S.newMargin k X) (Config.cast eN (U ω)) := fun ω => (hreg ω).mono le_rfl (fun _ _ => subset_rfl) inter_subset_right
  have hO : ∀ ω, StepOuter G g φ₁ φ₂ (Fin.last n) (S.outerRecs Λ hmw hC (Fin.last n)) Nb (fun l => Form1.cast eN (cutForms (n + 1) (F ω) l)) := fun ω =>
    cast_cutForms eN (n + 1) (F ω) ▸ h𝔉 _ (hF𝔉 ω) (hF' ω)
  have hone : (1 : Site C.size → GLN) ∈ (adn) X := fun q _ y _ =>
    anchorBound_one (mul_nonneg (mul_nonneg zero_le_one (mul_nonneg C.anchorConst_pos.le (c.collection.ρ₂_pos q.1).le)) (by positivity))
  refine ⟨hU', fun ω => ?_, hO, fun ω => ?_⟩
  · obtain ⟨-, h1, -⟩ := exists_cast_boundaryField (S := S) (k := k) hrb (fun l μ x => GaugeGroup.lie_subset_lieC (hbl ω l μ x)) (hbb ω) (hboff ω)
    exact h1
  obtain ⟨Sb', hh', hhb', hoff', hd', hread⟩ := exists_cast_boundaryField (S := S) (k := k) hrb (fun l μ x => GaugeGroup.lie_subset_lieC (hbl ω l μ x)) (hbb ω) (hboff ω)
  obtain ⟨P, F', hJ, hPj, hΩ, hPX, hPb, hPJ, hPU, hA⟩ := hbg ω
  have hsub : C.toScales.toTorus (S.termSet k X) ⊆ P.X := (Scales.toTorus_mono Finset.inter_subset_right).trans hPX
  have hsep := isSeparated_of_seqDom hj hPj hΩ hRM
  have hJ' := hJ.restrict_set (S := D₀.toSeqDom) h28 hρ hsep hsub
  have hr' : IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin k X) P.U := by
    rw [hPj, hPU]
    exact (hr ω).mono le_rfl (fun l hl => (hΩ l hl).le) subset_rfl
  have hsep' := isSeparated_of_seqDom (P := P.restrict P.j P.Ω (C.toScales.toTorus (S.termSet k X))) hj hPj hΩ hRM
  have hg := hgood (h𝔉c _ (hF𝔉 ω)) (cutForms_mem (hF' ω)) (p := p ω) (hJ'.large hρ hsep') hsep' hPj hΩ rfl hr' (Rb := fun l => Sb' (l + 1)) (Sb := Sb') (ad := {1})
    (fun l μ x hb hA => hread l (mem_readRecs_of_old l μ x hb hA)) (fun _ => subset_rfl) (fun r hr => by rw [mem_singleton_iff.1 hr]; exact hone)
  have h1 := hg.near_ofBackground hle (hU' ω) hPb hPJ hPU hA (mem_singleton _) hrb
    (isStepArg_ofRegular (βd := Q.βd) (hr ω) hτ (mul_nonneg two_pos.le hν0) hγ0 htγ) hhb' hh' hoff'
  have h2 := eventually_mem_stepBounds_ofBackground (B := 1 + θ') (Bo := S.outerRecs Λ hmw hC) (δ := fun l : Fin (n + 1) => 2 * c.boundaryFieldRadius (l + 1)) hle (hU' ω) hh'
    (isStepArg_ofRegular (βd := Q.βd) (n' := 2 * ν₁) (hr ω) hτ (mul_nonneg two_pos.le hν0) hγ0 htγ) hε (lt_add_of_pos_right 1 hθ') fun l e _ => hd' l e.1 e.2
  refine stepRep_ofBackground hle (hU' ω) hh' (isStepArg_ofRegular (hr ω) hτ (add_nonneg (mul_nonneg two_pos.le hν0) hε.le) (add_nonneg hγ0 hε.le) (htγ.trans (le_add_of_nonneg_right hε.le)))
    hθ'.le hδ (hO ω) (fun e _ => hd' _ e.1 e.2) ?_
  filter_upwards [h1, h2] with z k1 k2
  exact ⟨hO ω, (cast_cutForms eN (n + 1) (F ω)).symm ▸ k1, k2⟩

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop
