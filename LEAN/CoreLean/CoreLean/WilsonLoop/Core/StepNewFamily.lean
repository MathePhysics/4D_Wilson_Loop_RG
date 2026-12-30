module

public import CoreLean.WilsonLoop.Core.DensityStepBg
public import CoreLean.WilsonLoop.Core.DensityStepDefined
public import CoreLean.WilsonLoop.Core.StepLayerRead

@[expose] public section

/-!
# The new boundary family of a step of a density

Core (`BALABAN_CORE.tex`), `thm:step-density`: the numbers `P(X)` of the steps are parts on the arguments near the joined pairs; the family formed from them has every clause of a density, is
defined at the joined pairs, and has at the backgrounds of the steps the values of the new boundary terms.

* `HistoryTests.BoundaryChangeStep.newArgs_ofBackground`: the arguments of a background, and the normal forms of their transforms, lie in the set of the arguments of the new family.
* `HistoryTests.BoundaryChangeStep.exists_newFamily`: **the new boundary family**, from the parts of the numbers `P(X)`.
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
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- The transform of transported arguments. -/
theorem BdArgs.cast_gauge {m m' j : ℕ} [NeZero m] [NeZero m'] (e : m = m') {Y : Finset (Site m)} {Y' : Finset (Site m')} (hY : Y' = Y.image (Site.cast e)) (u : Site m → GLN) (s : BdArgs N m j Y) :
    BdArgs.cast e hY (s.gauge u) = (BdArgs.cast e hY s).gauge fun y => u (y.cast e.symm) := by
  subst e
  have h1 : Y' = Y := hY.trans Finset.image_id
  subst h1
  rfl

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "BBn" => (ℓn).partsFamily G (Fin.last n) ρc Sbn k (fun m => 1 * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)) Dat val

/-- **A boundary field of the density on the lattice of the step**: it has its values in `𝔤ᶜ`, is a boundary field on the transported bonds, vanishes off them, and is smaller than twice the radius;
the bonds which a new term reads belong to the transported bonds. -/
theorem exists_cast_boundaryField {k : ℕ} (hrb : (ρc).IsValid (n + 1)) {h : Fin (n + 1) → Form1 N C.size} (hh : ∀ l μ x, h l μ x ∈ G.lieC) (hhb : IsBoundaryField G ρc (n + 1) Sbn h)
    (hoff : ∀ (l : Fin (n + 1)) μ x, (μ, x) ∉ Sbn ((l : ℕ) + 1) → h l μ x = 0) :
    ∃ Sb' : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom)), (∀ l μ x, Form1.cast eN (h l) μ x ∈ G.lieC) ∧ IsBoundaryField G ρc (n + 1) Sb' (fun l => Form1.cast eN (h l)) ∧
      (∀ (l : Fin (n + 1)) μ x, (μ, x) ∉ Sb' ((l : ℕ) + 1) → Form1.cast eN (h l) μ x = 0) ∧ (∀ (l : Fin (n + 1)) μ x, ‖Form1.cast eN (h l) μ x‖ < 2 * c.boundaryFieldRadius (l + 1)) ∧
      ∀ {X : Finset (C.pi (n + 1) hk).Idx} (l : Fin (n + 1)), S.readRecs Sbn k X l ⊆ Sb' (l + 1) := by
  have hh' : ∀ l μ x, Form1.cast eN (h l) μ x ∈ G.lieC := fun l μ x => by
    obtain ⟨y, rfl⟩ := exists_cast_eq (ℓn).toDomainSeq x
    rw [Form1.cast_apply_cast]
    exact hh l μ y
  -- the bonds of the boundary fields on the lattice of the step
  obtain ⟨Sb', hSb'⟩ : ∃ Sb' : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom)), Sb' = fun l => {e | (e.1, e.2.cast (eN).symm) ∈ Sbn l} := ⟨_, rfl⟩
  have hSb : ∀ l μ (x : Site C.size), (μ, x.cast eN) ∈ Sb' l ↔ (μ, x) ∈ Sbn l := fun l μ x => by
    rw [hSb']
    change (μ, (x.cast eN).cast (eN).symm) ∈ Sbn l ↔ _
    rw [Site.cast_cast_symm]
  have hhb' : IsBoundaryField G ρc (n + 1) Sb' (fun l => Form1.cast eN (h l)) := fun l μ x hx => by
    obtain ⟨y, rfl⟩ := exists_cast_eq (ℓn).toDomainSeq x
    have e : Form1.cast eN (h l) μ (y.cast eN) = h l μ y := Form1.cast_apply_cast ..
    have h1 := hhb l μ y ((hSb _ _ _).1 hx)
    exact ⟨Set.mem_of_eq_of_mem e h1.1, (congrArg norm e).trans_lt h1.2⟩
  have hoff' : ∀ (l : Fin (n + 1)) μ x, (μ, x) ∉ Sb' ((l : ℕ) + 1) → Form1.cast eN (h l) μ x = 0 := fun l μ x hx => by
    obtain ⟨y, rfl⟩ := exists_cast_eq (ℓn).toDomainSeq x
    rw [Form1.cast_apply_cast]
    exact hoff l μ y fun hy => hx ((hSb _ _ _).2 hy)
  have hf0 : ∀ l : Fin (n + 1), 0 < c.boundaryFieldRadius (l + 1) := fun l => (hrb.field_mem (l + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt l.2)).1
  have hd' : ∀ (l : Fin (n + 1)) μ x, ‖Form1.cast eN (h l) μ x‖ < 2 * c.boundaryFieldRadius (l + 1) := fun l μ x => by
    by_cases hx : (μ, x) ∈ Sb' ((l : ℕ) + 1)
    · refine (hhb' l μ x hx).2.trans_le ?_
      have h1 : (2⁻¹ : ℝ) ^ (n + 1 - ((l : ℕ) + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 (hf0 l).le
      change c.boundaryFieldRadius (l + 1) * (1 + 1 * 2⁻¹ ^ (n + 1 - ((l : ℕ) + 1))) / 2 ≤ _
      linarith only [h2, (hf0 l).le]
    · rw [hoff' l μ x hx, norm_zero]
      exact mul_pos two_pos (hf0 l)
  have hread : ∀ {X : Finset (C.pi (n + 1) hk).Idx} (l : Fin (n + 1)), S.readRecs Sbn k X l ⊆ Sb' (l + 1) := fun l e he => by
    rw [hSb']
    obtain ⟨A, -, h1⟩ := (BoundaryGeometry.mem_reachBondsIn _).1 he
    exact h1.1
  exact ⟨Sb', hh', hhb', hoff', hd', hread⟩

/-- **The arguments of a background and the normal forms of their transforms by `G` lie in the set of the arguments of the new family.** The background is a joined pair with trivial forms (`hP`),
and near such pairs the conditions `𝒟` on the arguments hold (`hgood`); the boundary field vanishes off its bonds. -/
theorem newArgs_ofBackground {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hG : G.LieInput} (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified)
    {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} (hρ : ρ.IsValid N C.L) {R : RTermFamily N (C.pi (n + 1) hk)} {D : ℕ → ℕ}
    {Ro : (i : Fin n) → RTermFamily N (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)))} {X : Finset (C.pi (n + 1) hk).Idx} {k : ℕ}
    (hT : TermPairSet G (ℓn).support (newTermPairs (Λi := (ℓn).innerΛ (n + 1) hk) R ℓn D Ro X ((ℓn).boundarySupport (n + 1) hk 0 k X))) {U : Config N C.size} (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hq : PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) U ∈ newTermPairs (Λi := (ℓn).innerΛ (n + 1) hk) R ℓn D Ro X ((ℓn).boundarySupport (n + 1) hk 0 k X))
    -- the numbers
    {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : σ.newΛ = Λ) {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {θ θ' t₀ ν₁ γ₀ ε g φ₁ φ₂ : ℝ}
    {τ : ℕ → ℝ} (hθ : 0 ≤ θ) (hθ' : θ < θ') (hε : 0 < ε) (hθr : ∀ m, 1 ≤ m → n ≤ m → m ≤ n + 1 → c.rotationRadius m ≤ θ) (hτ : ∀ l ≤ n + 1, τ l ≤ t₀) (hν : ∀ l ≤ n + 1, ρ.ρ₁ l ≤ ν₁)
    (hγ₀ : ∀ l ≤ n + 1, ρ.ρ₀ l / ρ.CJ ≤ γ₀) (hν0 : 0 ≤ ν₁) (hν1 : ν₁ < 1 / 1024) (hγ : 0 ≤ γ₀) (htγ : t₀ ≤ γ₀) (hrb : (ρc).IsValid (n + 1))
    {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))}
    {𝒟 : Finset (C.pi (n + 1) hk).Idx → ScaleForms N (SequenceAverages.N0 S.seqDom) → t.Pending → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
    {F : ScaleForms N C.size} (hF : StepOuter G g φ₁ φ₂ (Fin.last n) (S.outerRecs Λ hmw hC (Fin.last n)) Nb (fun l => Form1.cast eN (F l))) {p : t.Pending}
    -- the pair of the background
    {s₀ : PairSize} {P : PairData D₀.toSeqDom N} {F' : BaseForms N D₀.toSeqDom} (hP : (P, F') ∈ formedSet Q ρ 𝓡 s₀) (hPj : P.j = n + 1) (hΩ : ∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l)
    (hPX : P.X = C.toScales.toTorus (S.termSet k X)) (hPb : P.Ub = Config.cast eN U) (hPJ : P.J = _root_.CoreLean.current (aC S.seqDom) hG (Config.cast eN U)) (hPU : P.U = Config.cast eN U)
    (hA : ∀ μ y, F'.A μ y = 0) (hreg : IsRegularIn hG S.seqDom τ (n + 1) S.seqDom.Ω (S.newMargin k X) (Config.cast eN U))
    (hgood : ∀ {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {ad : Set (Site (SequenceAverages.N0 S.seqDom) → GLN)},
      (∀ l : Fin (n + 1), S.readRecs Sbn k X l ⊆ Rb l) → (∀ l, Rb l ⊆ Sb (l + 1)) → (∀ r ∈ ad, (fun x : Site C.size => r (x.cast eN)) ∈ (adn) X) →
      IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
        (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (𝒟 X (fun l => Form1.cast eN (F l)) p) (S.termSites k X) S.labelSites Rb (S.fieldZone k X) (S.formZone k X) t₀ ν₁ γ₀
        (fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) ρc Sb ad P F')
    -- the boundary field
    {h : Fin (n + 1) → Form1 N C.size} (hh : ∀ l μ x, h l μ x ∈ G.lieC) (hhb : IsBoundaryField G ρc (n + 1) Sbn h) (hoff : ∀ (l : Fin (n + 1)) μ x, (μ, x) ∉ Sbn ((l : ℕ) + 1) → h l μ x = 0) :
    ((PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) U, 1, h) : BdArgs N C.size (n + 1) _) ∈
        S.newArgs hG Λ hmw hC k R D Ro Q.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' (fun l => 2 * c.boundaryFieldRadius (l + 1)) g φ₁ φ₂ Nb 𝒟 X F p ∧
      ∀ u : Site C.size → GLN, (∀ x, u x ∈ G.carrier) → u ∈ (adn) X →
        (BdArgs.gauge u (PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) U, 1, h)).normal (ℓn).support (BoundaryFamily.readBonds ((ℓn).boundaryGeometry (n + 1) hk) Sbn 0 k X) ∈
          S.newArgs hG Λ hmw hC k R D Ro Q.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' (fun l => 2 * c.boundaryFieldRadius (l + 1)) g φ₁ φ₂ Nb 𝒟 X F p := by
  have hU' : ∀ μ x, Config.cast eN U μ x ∈ G.carrier := fun μ x => by
    obtain ⟨y, rfl⟩ := exists_cast_eq (ℓn).toDomainSeq x
    rw [Config.cast_apply_cast]
    exact hU μ y
  obtain ⟨Sb', hh', hhb', hoff', hd', hread⟩ := exists_cast_boundaryField (S := S) (k := k) hrb hh hhb hoff
  have hnum : ∀ m : ℕ, 0 ≤ 1 * (C.anchorConst * c.collection.ρ₂ m) * (2⁻¹ : ℝ) ^ (n + 1 - m) := fun m =>
    mul_nonneg (mul_nonneg zero_le_one (mul_nonneg C.anchorConst_pos.le (c.collection.ρ₂_pos m).le)) (by positivity)
  have hone : (1 : Site C.size → GLN) ∈ (adn) X := fun q _ y _ => anchorBound_one (hnum q.1)
  have e1 : BdArgs.cast eN (rfl : S.termSites k X = _) ((PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) U, 1, h) : BdArgs N C.size (n + 1) _) =
      (PairOn.ofCurrent (aC S.seqDom) hG (S.termSites k X) (Config.cast eN U), 1, fun l => Form1.cast eN (h l)) := BdArgs.cast_ofCurrent ..
  have harg := isStepArg_ofRegular (βd := Q.βd) (n' := 2 * ν₁) hreg hτ (mul_nonneg two_pos.le hν0) hγ htγ
  refine ⟨⟨⟨hq, mem_univ _⟩, ?_⟩, fun u hu hua => ⟨⟨hT.normal_gauge_mem hq hu, mem_univ _⟩, ?_⟩⟩
  · -- the arguments themselves
    rw [e1]
    exact mem_stepSet_ofBackground hGc hh' harg hε (hθ.trans_lt hθ') hF (fun l e _ => hd' l e.1 e.2)
      ((hgood (Rb := fun l => Sb' (l + 1)) (Sb := Sb') (ad := {1}) hread (fun _ => subset_rfl) (fun r hr => by rw [mem_singleton_iff.1 hr]; exact hone)).near_ofBackground hle hU' hPb hPJ hPU hA
        (mem_singleton _) hrb harg hhb' hh' hoff')
      (RepArgs.represents_ofBackground hU' hle) (fun b => current_mem_lieC _ hG (fun μ z => hle (hU' μ z)) _ _) (mem_univ _)
  · -- the normal forms of the transforms
    have e2 : ∀ l μ (x : Site C.size), (μ, x.cast eN) ∈ S.readRecs Sbn k X l ↔ (μ, x) ∈ BoundaryFamily.readBonds ((ℓn).boundaryGeometry (n + 1) hk) Sbn 0 k X l := fun l μ x => by
      change (μ, (x.cast eN).cast (eN).symm) ∈ ((ℓn).boundaryGeometry (n + 1) hk).reachBondsIn Sbn 0 k X (l + 1) ↔ _
      rw [Site.cast_cast_symm]
    have e3 : BdArgs.cast eN (rfl : S.termSites k X = _) (BdArgs.gauge u ((PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) U, 1, h) : BdArgs N C.size (n + 1) _)) =
        BdArgs.gauge (fun y => u (y.cast (eN).symm)) (PairOn.ofCurrent (aC S.seqDom) hG (S.termSites k X) (Config.cast eN U), 1, fun l => Form1.cast eN (h l)) :=
      (BdArgs.cast_gauge ..).trans (congrArg _ e1)
    rw [BdArgs.cast_normal eN (rfl : S.termSites k X = _) (W' := S.labelSites) rfl e2, e3]
    have hu' : ∀ y : Site (SequenceAverages.N0 S.seqDom), u (y.cast (eN).symm) ∈ G.carrier := fun y => hu _
    have hau : (fun x : Site C.size => u ((x.cast eN).cast (eN).symm)) ∈ (adn) X := by
      have e : (fun x : Site C.size => u ((x.cast eN).cast (eN).symm)) = u := funext fun x => congrArg u (Site.cast_cast_symm _ x)
      rw [e]
      exact hua
    obtain ⟨j', Ω', X', Ub', J', V'⟩ := P
    dsimp only at hPj hΩ hPX hPb hPJ hPU
    subst hPj hPX hPb hPJ hPU
    have himg : ∀ (A : Finset (Site C.size)) (y : Site (SequenceAverages.N0 S.seqDom)), y ∈ (A.image (Site.cast eN) : Finset (Site (SequenceAverages.N0 S.seqDom))) ↔ y.cast (eN).symm ∈ A := fun A y =>
      Finset.mem_image.trans ⟨fun ⟨z, hz, e⟩ => by rw [← e, Site.cast_cast_symm]; exact hz, fun hy => ⟨_, hy, Site.cast_symm_cast _ _⟩⟩
    refine mem_stepSet hGc hε hθ hθ' hF ?_ (mem_univ _)
    have h3 := mem_stepDat_of_formed (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
      (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) (Y := S.termSites k X) (W := S.labelSites) (Rb := S.readRecs Sbn k X) (Bo := S.outerRecs Λ hmw hC)
      (Ωb := fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) (rb := ρc) (Sb := Sb') (ad := {r | (fun x : Site C.size => r (x.cast eN)) ∈ (adn) X}) (r := 1) (θ := θ)
      (h := fun l => Form1.cast eN (h l)) (u := fun y => u (y.cast (eN).symm)) hle hρ hP (isReadBy_termZones (S := S) hΩ hτ hν hγ₀ hν1)
      (hreg.mono le_rfl (fun l hl => (hΩ l hl).le) S.fieldZone_subset) hrb
      (fun x _ => ⟨G.complexified.one_mem, fun l hl hl' _ _ => adBound_one (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_one (hrb.rotation_mem l hl hl').1.le) (by positivity)))⟩)
      hhb' hread hθ (fun l e he _ => by
        obtain ⟨m, m1, m2, m3, m4, m5⟩ := outerRecs_layer hΛ he
        exact ⟨m, m1, m3, m4.imp_left (himg _ _).2, fun hm => m5 ((himg _ _).1 hm), hθr m m1 m2 m3⟩)
      (hgood (fun _ => subset_rfl) hread fun _ hr => hr) hone hu' (by rw [mul_one]; exact hau)
    exact h3

/-- **The conditions on the arguments of a new term**: those of the old terms, and the pair on the support lies in the space of several scales. -/
def newDomain (S : H.BoundaryChangeStep eM₁ R₂ σ) (Pd : PairSpaceParams N C G) (k : ℕ) (A₀ A₁ : ℕ → ℝ)
    (𝒟₀ : Finset (C.pi (n + 1) hk).Idx → ScaleForms N (SequenceAverages.N0 S.seqDom) → t.Pending → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))) (X : Finset (C.pi (n + 1) hk).Idx)
    (fl : ScaleForms N (SequenceAverages.N0 S.seqDom)) (p : t.Pending) : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)) :=
  𝒟₀ X fl p ∩ layerRead (ℓn).toDomainSeq Pd (ℓn).Ω (n + 1) (S.termSet k X) A₀ A₁

/-- The truncation of the fluctuation fields commutes with the change of the lattice. -/
theorem cast_cutForms {m m' : ℕ} [NeZero m] [NeZero m'] (e : m = m') (j : ℕ) (F : ScaleForms N m) : (fun l => Form1.cast e (cutForms j F l)) = cutForms j fun l => Form1.cast e (F l) := by
  subst e
  rfl

/-- **The new boundary family of a step of a density** (Core, `thm:step-density`). The numbers `P(X)` of a family of steps are parts on the arguments of the step with the conditions `newDomain`
(`hP`), their bounds with those of the subtracted and the collected terms are at most `B₀ e^{-κ d(X)}` (`hB`), and the conditions of the old terms hold near the joined pairs (`hgood`). Then one family
has every clause of a density at the last scale, is defined at the joined pairs, and has at every background of the family the value of the new boundary term. -/
theorem exists_newFamily {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn₀ : n ≤ D₀.toSeqDom.k} (hj : n + 1 ≤ S.seqDom.k) (h : t.IsDensityTerm c Dc Sp) (h28 : 28 ≤ C.L)
    (hM1 : 1 ≤ C.eM) (hR24 : ∀ j ≤ n + 1, 24 ≤ C.R j) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii}
    {𝓡 : Set (Root D₀.toSeqDom N)} (hρ : ρ.IsValid N C.L) (hρ₂ : 0 < ρ.ρ₂ n) (hRM : 3 * (C.L : ℝ) ≤ ((S.seqDom.R * C.L ^ C.eM : ℕ) : ℝ)) {τ : ℕ → ℝ}
    {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))} (h𝔉c : ∀ fl ∈ 𝔉, cutForms (n + 1) fl ∈ 𝔉) {k : ℕ} (hkR : k ≤ C.R (n + 1) / 8 + 4)
    -- the spaces of pairs
    {Pd : PairSpaceParams N C G} (hSp : ∀ i Ω Y a₀ a₁, Sp.layerPairs i Ω Y a₀ a₁ = layerPairSpace Pd Ω i Y a₀ a₁) (hQβ : Q.βd = Pd.βd) (hQB : Q.Br = Pd.Br) {A₀ A₁ : ℕ → ℝ}
    (hα₀ : ∀ l ≤ n + 1, ρ.factor .large (n + 1) l * ρ.ρ₀ l < layerFactor Pd.β (n + 1) l * A₀ l) (hα₁ : ∀ l ≤ n + 1, ρ.factor .large (n + 1) l * ρ.ρ₁ l < layerFactor Pd.β (n + 1) l * A₁ l)
    (hα₂ : ∀ l ≤ n + 1, ρ.gaugeFactor .large * ρ.ρ₀ l ≤ A₀ l)
    (hgaugeN : ∀ X (U : Config N (SequenceAverages.N0 S.seqDom)), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ (n + 1) S.seqDom.Ω (S.newMargin k X) U →
      LayerGauges S.seqDom G Q.Br S.seqDom.Ω (n + 1) (C.toScales.toTorus (S.termSet k X)) (fun l => ρ.gaugeFactor .large * ρ.ρ₀ l) U)
    (hgaugeA : ∀ j ≤ n, ∀ A ⊆ t.label.support, ∀ U : Config N (SequenceAverages.N0 S.seqDom), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ j S.seqDom.Ω
      (extSet S.seqDom (C.toScales.toTorus A) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k j)) ∩
        latSupport S.seqDom (Site.cast eN '' (t.label.supportPlus : Set (Site C.size)))) U →
      LayerGauges S.seqDom G Q.Br S.seqDom.Ω j (C.toScales.toTorus A) (fun l => ρ.θ * ρ.ρ₀ l) U)
    -- the new regular terms, the new `𝐑`-terms, and the collected terms
    {E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)} {𝔘E : PairSets N (C.pi (n + 1) hk)} {E₀ κE : ℝ} (hE : E.IsReadRegular G 𝔘E E₀ κE) (hE₀ : 0 ≤ E₀)
    {R : RTermFamily N (C.pi (n + 1) hk)} {𝔘R : (X : Finset (C.pi (n + 1) hk).Idx) → Set (PairOn N (R.sites X))} {ρR : CubeGrid C.size} {ϱ κR : ℝ} (hRb : R.IsBounded G 𝔘R ρR ϱ κR)
    (hRo : R.HasOpenDomains G) (hϱ : 0 ≤ ϱ) (hw : R.width = 0) (hnew : ∃ r, (R.castGrid D₀.size_eq_N0 (stepGrid D₀.toSeqDom hk) rfl).IsDefinedOnJoined (hj := hk) r Q ρ 𝓡 .large)
    {𝔘o : (i : Fin n) → (X : Finset (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).Idx) → Set (PairOn N ((t.rFamily i).sites X))} {ρo : Fin n → CubeGrid C.size} {ϱo : Fin n → ℝ} {κo : ℝ}
    (ho : ∀ i, (t.rFamily i).IsBounded G (𝔘o i) (ρo i) (ϱo i) κo) (hoo : ∀ i, (t.rFamily i).HasOpenDomains G) (hϱo : ∀ i, 0 ≤ ϱo i)
    (hdefR : ∀ i : FinerIdx (S := D₀.toSeqDom) hn₀, 1 ≤ (i.1 : ℕ) → ∃ r, (t.action.rFam D₀ hn₀ i).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans hn₀) r Q ρ 𝓡)
    {bC : Finset (C.pi (n + 1) hk).Idx → Fin n → ℝ} (hbC₀ : ∀ X i, 0 ≤ bC X i)
    (hbC : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ i : Fin n, ∀ hD : ((i : ℕ) + 1) + c.collection.depth C (i + 1) = n + 1,
      IsCollectedBound C (Nat.succ_le_of_lt (i.2.trans hk)) hD hk X (ϱo i) κo (bC X i))
    -- the numbers of the arguments
    {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : σ.newΛ = Λ) {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {θ θ' t₀ ν₁ γ₀ ε g φ₁ φ₂ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ < θ') (hε : 0 < ε) (hθr : ∀ m, 1 ≤ m → n ≤ m → m ≤ n + 1 → c.rotationRadius m ≤ θ) (hτ : ∀ l ≤ n + 1, τ l ≤ t₀) (hν : ∀ l ≤ n + 1, ρ.ρ₁ l ≤ ν₁)
    (hγ₀ : ∀ l ≤ n + 1, ρ.ρ₀ l / ρ.CJ ≤ γ₀) (hν1 : ν₁ < 1 / 1024) (htγ : t₀ ≤ γ₀) (hrb : (ρc).IsValid (n + 1)) {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))}
    (h𝔉 : ∀ fl ∈ 𝔉, (∀ l μ x, fl l μ x ∈ G.lie) → StepOuter G g φ₁ φ₂ (Fin.last n) (S.outerRecs Λ hmw hC (Fin.last n)) Nb (cutForms (n + 1) fl))
    -- the conditions of the old terms
    {𝒟₀ : Finset (C.pi (n + 1) hk).Idx → ScaleForms N (SequenceAverages.N0 S.seqDom) → t.Pending → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
    (h𝒟f : ∀ X, (ℓn).bdRelics (Fin.last n) X = ∅ → ∀ F p p', 𝒟₀ X F p = 𝒟₀ X F p')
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
    (hreg : ∀ ω, IsRegularIn hG S.seqDom τ (n + 1) S.seqDom.Ω (latSupport S.seqDom (Site.cast eN '' ((ℓn).supportPlus : Set (Site C.size)))) (Config.cast eN (U ω)))
    -- the numbers `P(X)`
    {Pt : Ωs → Finset (C.pi (n + 1) hk).Idx → ℂ} {bP : Finset (C.pi (n + 1) hk).Idx → ℝ}
    (hEm : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ hXY : (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).boundarySupport (n + 1) hk 0 k X, (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).Λ (n + 1) →
      ∀ F p (s : BdArgs N C.size (n + 1) ((ℓn).boundarySupport (n + 1) hk 0 k X)), BdArgs.cast eN (rfl : S.termSites k X = _) s ∈
        stepSet hG S.seqDom S.labelSites (S.fieldZone k X) (S.formZone k X) Q.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' (S.outerRecs Λ hmw hC) (fun l => 2 * c.boundaryFieldRadius (l + 1)) g φ₁ φ₂ (Fin.last n) Nb
          univ (S.newDomain Pd k A₀ A₁ 𝒟₀ X) F p → s.1.restrict hXY ∈ 𝔘E X)
    (hP : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), HasPart G S.labelSites (S.readRecs Sbn k X) (((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN))
      (stepSet hG S.seqDom S.labelSites (S.fieldZone k X) (S.formZone k X) Q.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' (S.outerRecs Λ hmw hC) (fun l => 2 * c.boundaryFieldRadius (l + 1)) g φ₁ φ₂ (Fin.last n) Nb
        univ (S.newDomain Pd k A₀ A₁ 𝒟₀ X))
      (fun ω l => Form1.cast eN (cutForms (n + 1) (F ω) l)) p (fun ω => (PairOn.ofCurrent (aC S.seqDom) hG (S.termSites k X) (Config.cast eN (U ω)), 1, fun i => Form1.cast eN (hb ω i)))
      ((ℓn).bdRelics (Fin.last n) X = ∅) (fun ω => Pt ω X) (bP X))
    {B₀ κ : ℝ}
    (hB : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), bP X + ((C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X ∩ (ℓn).innerΛ (n + 1) hk)).card * (E₀ * Real.exp (-κE * (C.pi (n + 1) hk).linSize X)) +
      ϱ * Real.exp (-κR * (C.pi (n + 1) hk).linSize X) + ∑ i, bC X i ≤ B₀ * Real.exp (-κ * (C.pi (n + 1) hk).linSize X)) :
    ∃ Dat val, (((BBn).IsBounded G ((ℓn).boundaryDomains (Fin.last n)) (fun X ↦ Sp.layerPairsIn (n + 1) (ℓn).Ω A₀ A₁ (ℓn).support ((BBn).support X)) ((ℓn).rotationLayers (n + 1) hk) ρc
          ((ℓn).boundaryGeometry (n + 1) hk) Sbn (adn) B₀ κ ∧
        (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ F p, ∀ s ∈ (BBn).domain X F p, s.2.1 ∈ (adn) X) ∧
        (BBn).HasOpenDomains G ((ℓn).boundaryDomains (Fin.last n)) ((ℓn).rotationLayers (n + 1) hk) ρc ((ℓn).boundaryGeometry (n + 1) hk) Sbn (adn)) ∧
      (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ¬ (BBn).PendingFree X → ((ℓn).bdRelics (Fin.last n) X).Nonempty) ∧
      (BBn).ReadsOn ((ℓn).boundaryDomains (Fin.last n)) (ℓn).support ∧
      (BBn).ReadsRotatedFields G ((ℓn).boundaryDomains (Fin.last n)) (fun X => ((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors) ∧ (BBn).IsRealOnReal G) ∧
      (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ s₀, (t.newFamilyData σ S.hLR (BBn) X).IsDefinedOver D₀ c Q ρ 𝓡 τ 𝔉 (ℓn).Ω 1 s₀) ∧
      (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ F p, ∀ s ∈ (BBn).domain X F p,
        s.1 ∈ newTermPairs (Λi := (ℓn).innerΛ (n + 1) hk) R ℓn (c.collection.depth C) (fun i => t.rFamily i) X ((ℓn).boundarySupport (n + 1) hk 0 k X)) ∧
      ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ ω,
        (PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω), 1, hb ω) ∈ (BBn).domain X (F ω) (p ω) ∧
        (BBn) X (PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω)) (F ω) (p ω) 1 (hb ω) =
          ((newBoundaryTerm (Pt ω) E R (aC S.seqDom) hG ((ℓn).Λ (n + 1)) ((ℓn).innerΛ (n + 1) hk) (U ω) X +
            ∑ i : Fin n, if hD : ((i : ℕ) + 1) + c.collection.depth C (i + 1) = n + 1 then
              (t.rFamily i).collectedBoundaryInto ℓn hD hk X (PairOn.ofCurrent (aC S.seqDom) hG ((C.pi (n + 1) hk).unionSites X) (U ω)) else 0).re : ℂ) := by
  -- the sites of the terms lie in the support of the label
  have hd : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), IsConn X := fun X hX => Cubes.mem_domains.1 (Finset.mem_filter.1 hX).1
  have hΛW : ∀ X : Finset (C.pi (n + 1) hk).Idx, (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).innerΛ (n + 1) hk → R.sites X ⊆ (ℓn).support := fun X hX => by
    have e : R.sites X = (C.pi (n + 1) hk).unionSites X := congrArg (fun w => (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter w X)) hw
    exact e.subset.trans ((ℓn).unionSites_enlargeIter_subset_support (w := 0) (Nat.succ_pos n) le_rfl hk (hR24 _ le_rfl) hX (Nat.zero_le 3))
  have hoW : ∀ X : Finset (C.pi (n + 1) hk).Idx, ∀ i : Fin n, ((i : ℕ) + 1) + c.collection.depth C (i + 1) = n + 1 → ∀ X' ∈ Cubes.domains (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).num,
      (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).unionSites X' ⊆ (ℓn).innerΛ (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)) →
        (t.rFamily i).sites X' ⊆ (C.pi (n + 1) hk).unionSites X → (t.rFamily i).sites X' ⊆ (ℓn).support := fun X i _ X' _ h1 _ =>
    (ℓn).unionSites_enlargeIter_subset_support (Nat.succ_pos _) (Nat.succ_le_succ i.2.le) _ (hR24 _ (Nat.succ_le_succ i.2.le)) h1
      ((ho i).width_eq.elim (fun h => h.trans_le (Nat.zero_le 3)) fun h => h.le)
  -- the conditions on the arguments hold near the joined pairs
  have good : ∀ (X : Finset (C.pi (n + 1) hk).Idx) (fl : ScaleForms N (SequenceAverages.N0 S.seqDom)), fl ∈ 𝔉 → (∀ l μ x, fl l μ x ∈ G.lie) → ∀ (p : t.Pending) {P : PairData D₀.toSeqDom N}
        {F : BaseForms N D₀.toSeqDom}, JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F) → P.j = n + 1 → (∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) →
        P.X = C.toScales.toTorus (S.termSet k X) → IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin k X) P.U →
      ∀ {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {ad : Set (Site (SequenceAverages.N0 S.seqDom) → GLN)},
      (∀ l : Fin (n + 1), S.readRecs Sbn k X l ⊆ Rb l) → (∀ l, Rb l ⊆ Sb (l + 1)) → (∀ r ∈ ad, (fun x : Site C.size => r (x.cast eN)) ∈ (adn) X) →
      IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
        (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (S.newDomain Pd k A₀ A₁ 𝒟₀ X (cutForms (n + 1) fl) p) (S.termSites k X) S.labelSites Rb (S.fieldZone k X) (S.formZone k X) t₀ ν₁ γ₀
        (fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) ρc Sb ad P F :=
    fun X fl hfl hlie p P F hP hPj hΩ hPX hr Rb Sb ad h1 h2 h3 =>
      (hgood (h𝔉c fl hfl) (cutForms_mem hlie) (hP.large hρ (isSeparated_of_seqDom hj hPj hΩ hRM)) (isSeparated_of_seqDom hj hPj hΩ hRM) hPj hΩ hPX hr
        (fun l μ x hb hA => h1 l (mem_readRecs_of_old l μ x hb hA)) h2 h3).inter
      (isGoodAt_newLayerRead h28 hle hρ hQβ hQB (hgaugeN X) hα₀ hα₁ hα₂ hP hPj hΩ hPX hr)
  -- the backgrounds
  have hbn : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ ω,
      ((PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω), 1, hb ω) : BdArgs N C.size (n + 1) _) ∈
          S.newArgs hG Λ hmw hC k R (c.collection.depth C) (fun i => t.rFamily i) Q.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' (fun l => 2 * c.boundaryFieldRadius (l + 1)) g φ₁ φ₂ Nb (S.newDomain Pd k A₀ A₁ 𝒟₀) X
            (cutForms (n + 1) (F ω)) (p ω) ∧
        ∀ u : Site C.size → GLN, (∀ x, u x ∈ G.carrier) → u ∈ (adn) X →
          (BdArgs.gauge u (PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω), 1, hb ω)).normal (ℓn).support (BoundaryFamily.readBonds ((ℓn).boundaryGeometry (n + 1) hk) Sbn 0 k X) ∈
            S.newArgs hG Λ hmw hC k R (c.collection.depth C) (fun i => t.rFamily i) Q.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' (fun l => 2 * c.boundaryFieldRadius (l + 1)) g φ₁ φ₂ Nb (S.newDomain Pd k A₀ A₁ 𝒟₀) X
              (cutForms (n + 1) (F ω)) (p ω) := fun X hX ω => by
    obtain ⟨P, F', hJ, hPj, hΩ, hPX, hPb, hPJ, hPU, hA⟩ := hbg ω
    have hsub : C.toScales.toTorus (S.termSet k X) ⊆ P.X := (Scales.toTorus_mono Finset.inter_subset_right).trans hPX
    have hsep := isSeparated_of_seqDom hj hPj hΩ hRM
    have hJ' := (hJ.large hρ hsep).restrict_set (S := D₀.toSeqDom) h28 hρ hsep hsub
    have hr : IsRegularIn hG S.seqDom τ (n + 1) S.seqDom.Ω (S.newMargin k X) (Config.cast eN (U ω)) := (hreg ω).mono le_rfl (fun _ _ => subset_rfl) inter_subset_right
    have hr' : IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin k X) P.U := by
      rw [hPj, hPU]
      exact hr.mono le_rfl (fun l hl => (hΩ l hl).le) subset_rfl
    have hq := mem_newTermPairs_of_joined (Λi := (ℓn).innerΛ (n + 1) hk) (Y := (ℓn).boundarySupport (n + 1) hk 0 k X) h hj h28 hM1 hR24 hle hρ hρ₂ hRM hdefR hw hnew hgaugeA (hd X hX) id hJ' hPj hΩ rfl hr'
    have e : pairRestrict ((ℓn).boundarySupport (n + 1) hk 0 k X) ((fun μ x => P.Ub μ (x.cast eN)), fun μ x => P.J μ (x.cast eN)) =
        PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω) := by
      rw [hPb, hPJ]
      exact congrArg₂ PairOn.mk (funext fun b => Config.cast_apply_cast ..) (funext fun b => current_cast ..)
    have ef := cast_cutForms eN (n + 1) (F ω)
    have hFl' : ∀ l μ x, Form1.cast eN (F ω l) μ x ∈ G.lie := fun l μ x => by
      obtain ⟨y, rfl⟩ := exists_cast_eq (ℓn).toDomainSeq x
      rw [Form1.cast_apply_cast]
      exact hF ω l μ y
    exact newArgs_ofBackground hGc hle hρ (termPairSet_newTermPairs (Cubes.mem_domains.2 (hd X hX)) hRb hRo (hΛW X) ho hoo (hoW X)) (hU ω) (Set.mem_of_eq_of_mem e.symm hq) hΛ hθ hθ' hε hθr hτ hν hγ₀
      ((hρ.ρ₁_nonneg 0).trans (hν 0 (Nat.zero_le _))) hν1 ((div_nonneg (hρ.ρ₀_nonneg 0) (zero_le_one.trans hρ.one_le_CJ)).trans (hγ₀ 0 (Nat.zero_le _))) htγ hrb (F := cutForms (n + 1) (F ω))
      (p := p ω) (𝒟 := S.newDomain Pd k A₀ A₁ 𝒟₀) (ef ▸ h𝔉 _ (hF𝔉 ω) hFl') hJ'.mem hPj hΩ rfl hPb hPJ hPU hA hr
      (fun h1 h2 h3 => ef ▸ good X _ (hF𝔉 ω) hFl' (p ω) hJ' hPj hΩ rfl hr' h1 h2 h3) (fun l μ x => GaugeGroup.lie_subset_lieC (hbl ω l μ x)) (hbb ω) (hboff ω)
  have hnum : ∀ m : ℕ, 0 ≤ 1 * (C.anchorConst * c.collection.ρ₂ m) * (2⁻¹ : ℝ) ^ (n + 1 - m) := fun m =>
    mul_nonneg (mul_nonneg zero_le_one (mul_nonneg C.anchorConst_pos.le (c.collection.ρ₂_pos m).le)) (by positivity)
  have hone : ∀ X, (1 : Site C.size → GLN) ∈ (adn) X := fun X q _ y _ => anchorBound_one (hnum q.1)
  have hreal : ∀ X ω, BdArgs.Real G ((PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω), 1, hb ω) : BdArgs N C.size (n + 1) _) := fun X ω =>
    ⟨PairOn.isReal_ofCurrent hG (Complex.ofReal_im _) (hU ω), fun _ => G.carrier.one_mem, hbl ω⟩
  obtain ⟨Dat, val, ⟨k1, k2, k3⟩, k4, k5, k6, k7, k8, k9, k10⟩ := exists_stepFamily (S := S) (b := fun m => 1 * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)) hGc hle hSp hrb hkR
    (𝒟 := S.newDomain Pd k A₀ A₁ 𝒟₀) (fun X _ F p => inter_subset_right) (fun X _ hf F p p' => congrArg (fun s => s ∩ layerRead (ℓn).toDomainSeq Pd (ℓn).Ω (n + 1) (S.termSet k X) A₀ A₁) (h𝒟f X hf F p p'))
    hE hE₀ hEm hRb hRo hϱ ho hoo hϱo hw (fun i hi => hR24 i (hi.trans (Nat.le_succ n))) hbC₀ hbC hP hB hF (fun X _ ω => hreal X ω)
    (fun X hX ω => ⟨(hbn X hX ω).1, by
      have h1 := (hbn X hX ω).2 1 (fun _ => G.carrier.one_mem) (hone X)
      rwa [BdArgs.gauge_one] at h1⟩)
  refine ⟨Dat, val, ⟨⟨k1, k2, k3⟩, k4, k5, k6, k7⟩, fun X hX => isDefined_stepFamily (hj := hj) h h28 hM1 hR24 hGc hle hρ hρ₂ hRM hdefR hRb hRo hw hnew ho hoo hgaugeA hΛ hθ hθ' hε hθr hτ hν hγ₀ hν1 h𝔉
    k1 k3 k5 k6 hX (hd X hX) (k9 X hX) (fun fl hfl hlie p P F hP hPj hΩ hPX hr => good X fl hfl hlie p hP hPj hΩ hPX hr (fun _ => subset_rfl) readRecs_subset fun r hr => hr),
    fun X hX F p s hs => (termPairSet_newTermPairs (Cubes.mem_domains.2 (hd X hX)) hRb hRo (hΛW X) ho hoo (hoW X)).of_normal (k8 X hX F p s hs).1.1, fun X hX ω => ?_⟩
  have hm : ((PairOn.ofCurrent (aC S.seqDom) hG ((ℓn).boundarySupport (n + 1) hk 0 k X) (U ω), 1, hb ω) : BdArgs N C.size (n + 1) _) ∈ (BBn).domain X (F ω) (p ω) := by
    have h1 : ∀ u : Site C.size → GLN, (∀ x, u x ∈ G.carrier) → u * 1 ∈ (adn) X → _ := fun u hu hua => (hbn X hX ω).2 u hu (mul_one u ▸ hua)
    refine k9 X hX (F ω) (p ω) _ (hone X)
      (fun x _ => ⟨G.complexified.one_mem, fun l hl hl' _ _ => adBound_one (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_one (hrb.rotation_mem l hl hl').1.le) (by positivity)))⟩)
      (fun l μ x hx => hbb ω l μ x hx.1) h1 fun u hu hua => ?_
    rw [(hreal X ω).conj_eq, conjForms_of_mem_lie (hF ω)]
    exact h1 u hu hua
  exact ⟨hm, k10 X hX ω hm⟩

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop
