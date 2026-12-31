module

public import CoreLean.WilsonLoop.Core.DerivedMembership
public import CoreLean.LAPairPot
public import CoreLean.LAStepRep

/-!
# The terms on the pairs of the constructions as a family of old terms

Core (`BALABAN_CORE.tex`), `def:derived-terms`, `prop:pairs-machinery`. The constructions of Section 11 read a family of old terms at the pairs of a class
(`TermDomain`) which contains the moves of its arguments. The class here consists of the pairs of `𝔘^c_m(X̂; α₀, α₁)` which a gauge transformation with
values in `G` carries into `𝔓_m(X̂)`; the constructions of `𝔓_m` are applied to the transforms of a formation as well. The arguments are the restrictions
to `X̂` of the pairs of the coarser scales and of the roots, with their gauge fields as the real parts, the trivial pair, and their transforms.

* `PairSpaceRep.congr_interior`: a representative reads the second entry at the interior bonds only.
* `orbitOver`: the pairs which a transformation with values in `G` carries into `𝔓_m(X̂)`, with their gauge fields.
* `IsMoveBase`, `IsMoveBase.move_mem`: the pairs over which the moves are made, and the moves.
* `derivedDomain`, `TermsOn.toOldFamily`: the class, and the family.
* `IsMoveBase.mem_arg`, `isMoveBase_of_root`, `background_mem_arg`, `isMoveBase_trivial`: the bases, the background, and the trivial pair are arguments.
-/

@[expose] public section

open Set Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

variable {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {m : ℕ} {α₀ α₁ : ℝ}

/-- **A representative reads the second entry at the interior bonds only**, except that the entry takes values in `𝔤^c`. -/
theorem _root_.CoreLean.RetainedSmallField.PairSpaceRep.congr_interior {X : Set Torus} {γ₀ : ℝ} {q q' : RetainedSmallField.PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat} (h : PairSpaceRep Q m X α₀ α₁ γ₀ q U A') (h1 : q'.1 = q.1)
    (h2 : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q'.2 b = q.2 b) (h3 : ∀ b, q'.2 b ∈ G.lieC) :
    PairSpaceRep Q m X α₀ α₁ γ₀ q' U A' := by
  have e : pairConfig S q' = pairConfig S q := congrArg (supportedConfigValue S (fineSet S X)) h1
  exact { h with
    second_mem := h3
    rep := fun b => by rw [h1]; exact h.rep b
    plaq_bound := by rw [e]; exact h.plaq_bound
    second_size := IsOfSize.congr_interior (fun μ x hI => by
      rw [formValue_on S _ hI.1, formValue_on S _ hI.1]
      exact h2 ⟨(μ, x), hI.1⟩ hI) h.second_size
    derived := by rw [e]; exact h.derived }

theorem supportGauge_supportGauge {W : Set Fine} (U : SupportedConfig S W N) (v w : Fine → GLN) :
    supportGauge (supportGauge U v) w = supportGauge U fun x => w x * v x := by
  funext b
  rw [supportGauge_apply, supportGauge_apply, supportGauge_apply]
  group

theorem supportGauge_id {W : Set Fine} (U : SupportedConfig S W N) : supportGauge U (fun _ => 1) = U := by
  funext b
  rw [supportGauge_apply, one_mul, _root_.inv_one, mul_one]

/-- **The pairs which a gauge transformation with values in `G` carries into `𝔓_m(X̂)`**, with their gauge fields: the constructions of `𝔓_m` are applied
to the simultaneous transforms of a formation as well. -/
def orbitOver (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root S N)) (m : ℕ) (α₀ α₁ : ℝ) (X : Set Torus) :
    Set (RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N) :=
  {p | ∃ w : Fine → GLN, (∀ x, w x ∈ G.carrier) ∧ (gaugePair S w p.1, supportGauge p.2 w) ∈ derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X}

theorem derivedOver_subset_orbitOver {X : Set Torus} : derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X ⊆ orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X := fun p hp =>
  ⟨fun _ => 1, fun _ => G.carrier.one_mem, by rwa [RetainedUnit.gaugePair_one, supportGauge_id]⟩

/-- The transforms of a pair of the class are in the class. -/
theorem gauge_mem_orbitOver {X : Set Torus} {q : RetainedSmallField.PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}
    (hq : (q, U) ∈ orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X) {v : Fine → GLN} (hv : ∀ x, v x ∈ G.carrier) :
    (gaugePair S v q, supportGauge U v) ∈ orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X := by
  obtain ⟨w, hw, h⟩ := hq
  refine ⟨fun x => w x * (v x)⁻¹, fun x => G.carrier.mul_mem (hw x) (G.carrier.inv_mem (hv x)), ?_⟩
  rw [RetainedUnit.gaugePair_gaugePair, supportGauge_supportGauge]
  simpa only [inv_mul_cancel_right] using h

omit [NeZero N] in
/-- The second entry of a transform. -/
theorem gaugePair_snd {X : Set Torus} (w : Fine → GLN) (p : RetainedSmallField.PairOn (N := N) S X) (b : XBonds S X) :
    (gaugePair S w p).2 b = Ad (w b.val.2) (p.2 b) := by
  show Ad (w b.val.2) (formValue S X p.2 b.val.1 b.val.2) = _
  rw [formValue_on S _ b.property]

omit [NeZero N] in
/-- The transforms of two pairs which agree but for the second entry off the interior bonds agree in the same way. -/
theorem gaugePair_congr_interior {X : Set Torus} (w : Fine → GLN) {q q' : RetainedSmallField.PairOn (N := N) S X} (h1 : q'.1 = q.1)
    (h2 : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q'.2 b = q.2 b) :
    (gaugePair S w q').1 = (gaugePair S w q).1 ∧
      ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → (gaugePair S w q').2 b = (gaugePair S w q).2 b :=
  ⟨congrArg (fun V => restrictSupport S (fineSet S X) ((supportedConfigValue S (fineSet S X) V).gauge w)) h1, fun b hb => by
    rw [gaugePair_snd, gaugePair_snd, h2 b hb]⟩

/-- Only the interior values of the second entry matter for the class. -/
theorem orbitOver_congr_interior {X : Set Torus} {q q' : RetainedSmallField.PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}
    (hq : (q, U) ∈ orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X)
    (h1 : q'.1 = q.1) (h2 : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q'.2 b = q.2 b) (h3 : ∀ b, q'.2 b ∈ G.lieC) :
    (q', U) ∈ orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X := by
  obtain ⟨w, hw, P, F, hF, hq1, hq2, hU, A', hrep⟩ := hq
  obtain ⟨e1, e2⟩ := gaugePair_congr_interior w h1 h2
  exact ⟨w, hw, P, F, hF, e1.trans hq1, fun b hb => (e2 b hb).trans (hq2 b hb), hU, A',
    hrep.congr_interior e1 e2 fun b => by rw [gaugePair_snd]; exact GaugeGroup.Ad_mem_lieC_of_mem (hw _) (h3 b)⟩

/-- **The pairs over which the moves on a domain `X̂` of the scale `m` are made**: a pair which is joined within a set `𝔈°_{m'}(Y; ρ̄)`, `m < m'`, `X̂ ⊂ Y`, `Y` interior
(`prop:far-terms-pairs`), or a pair which is joined within the roots on `X̂` at the scale `m` (`lem:minimiser-moves`). -/
inductive IsMoveBase (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root S N)) (m : ℕ) (X : Set Torus) (P : PairData S N) : Prop
  | coarse (F : BaseForms N S) (m' : ℕ) (Y : Set Torus) : JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m' Y p} (P, F) → m' ≤ S.k → m < m' → X ⊆ Y →
      IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X P
  | root (F : BaseForms N S) : JoinedToReal G {p | IsRootPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X p} (P, F) → IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X P

/-- **The numbers of the class** at the scale `m`: `α₀` and `α₁` are small against `r̄₀`, `r̄₁` and `r̄₂ = cr̄₀`, and the torus is large. -/
structure IsDerivedNumbers (S : SeqDom) (N : ℕ) (ρ : StepRadii) (r₀ r₁ c : ℝ) (m : ℕ) (α₀ α₁ : ℝ) : Prop where
  le_L : 28 ≤ S.L
  one_le_mM : 1 ≤ S.mM
  valid : (ρ.const r₀ r₁ c).IsValid N S.L
  scale : m ≤ S.k
  torus : 4 * (S.L ^ m + 2) < SequenceAverages.N0 S
  α₀_le : α₀ ≤ r₀ / (4 * ρ.CJ)
  α₁_le : α₁ ≤ r₁ / 4
  min_le : min α₀ α₁ ≤ c * r₀

/-- **The moves over a base**: the moved pair is a pair of `𝔓_m(X̂)`, if it is a representative over the gauge field of the base. -/
theorem IsMoveBase.move_mem {X : Set Torus} (hComplex : G.carrier ≤ G.complexified)
    (hn : IsDerivedNumbers S N ρ r₀ r₁ c m α₀ α₁) {P : PairData S N}
    (hP : IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X P) {q : RetainedSmallField.PairOn (N := N) S X} (hq1 : q.1 = restrictSupport S (fineSet S X) P.Ub)
    (hq2 : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q.2 b = P.J b.val.1 b.val.2) {A : Forms}
    {ψ' : Form0 N (SequenceAverages.N0 S)} (hA : IsMoveField Q m X P.U (c * r₀) A ψ') {A'' : XBonds S X → Mat}
    (h4 : PairSpaceRep Q m X α₀ α₁ α₀ (movedPair S hG q A ψ') (restrictSupport S (fineSet S X) P.U) A'') :
    (movedPair S hG q A ψ', restrictSupport S (fineSet S X) P.U) ∈ derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X := by
  obtain ⟨h5, h6⟩ := movedPair_eq_move hG P hq1 hq2 m P.Ω A ψ'
  cases hP with
  | coarse F m' Y h hk hm hX => exact ⟨_, _, h.move_deep hComplex hn.le_L hn.one_le_mM hn.valid hk hm hX hA, h5, h6, rfl, A'', h4⟩
  | root F h => exact ⟨_, _, h.move_root hComplex hn.le_L hn.one_le_mM hn.valid hn.scale hn.torus hA, h5, h6, rfl, A'', h4⟩

/-- The trivial pair on `X̂` at the scale `m`, over the whole torus. -/
def trivialData (hG : G.LieInput) (m : ℕ) (X : Set Torus) : PairData S N := ⟨m, fun _ => univ, X, 1, current (aC S) hG 1, 1⟩

/-- The transforms of the representatives at the scale `m` are representatives, over the transforms of the gauge fields (`pairSpaceRep_gauge` for small
`α₀`, `α₁`). -/
def RepGauge (Q : PairSetting hG S) (m : ℕ) (α₀ α₁ : ℝ) : Prop :=
  ∀ (X : Set Torus) (q : RetainedSmallField.PairOn (N := N) S X) (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat),
    PairSpaceRep Q m X α₀ α₁ α₀ q U A' → ∀ w : Fine → GLN, (∀ x, w x ∈ G.carrier) →
      ∃ A'', PairSpaceRep Q m X α₀ α₁ α₀ (gaugePair S w q) (supportGauge U w) A''

/-- **The arguments of the class**: the pairs with a gauge field which a transformation with values in `G` carries into the restriction of a base of the
moves, or of the trivial pair. -/
def baseArgs (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root S N)) (m : ℕ) (X : Set Torus) :
    Set (RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N) :=
  {p | ∃ w : Fine → GLN, (∀ x, w x ∈ G.carrier) ∧ ∃ P : PairData S N, (IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X P ∨ P = trivialData hG m X) ∧
    (gaugePair S w p.1).1 = restrictSupport S (fineSet S X) P.Ub ∧
      (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → (gaugePair S w p.1).2 b = P.J b.val.1 b.val.2) ∧
        supportGauge p.2 w = restrictSupport S (fineSet S X) P.U}

/-- The restriction of a base is an argument. -/
theorem mem_baseArgs {X : Set Torus} {P : PairData S N} (hP : IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X P ∨ P
    = trivialData hG m X) :
    (restrictPair S X P.Ub P.J, restrictSupport S (fineSet S X) P.U) ∈ baseArgs Q ρ r₀ r₁ c 𝓡 𝓡₀ m X :=
  ⟨fun _ => 1, fun _ => G.carrier.one_mem, P, hP, by rw [RetainedUnit.gaugePair_one]; rfl, fun b _ => by rw [RetainedUnit.gaugePair_one]; rfl,
    supportGauge_id _⟩

/-- **The class of the pairs of the constructions**, with its arguments. -/
def derivedDomain (𝓡 𝓡₀ : Set (Root S N)) (hComplex : G.carrier ≤ G.complexified) (hn : IsDerivedNumbers S N ρ r₀ r₁ c m α₀ α₁)
    (hgr : RepGauge Q m α₀ α₁)
    (htr : ∀ X, IsLocDomain S m X → IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X (trivialData hG m X)) : TermDomain Q m α₀ α₁ where
  set X := pairsOver (orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁) X ∩ pairSpace₂ Q m X α₀ α₁
  over X := {p | p ∈ orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X ∧ p.1 ∈ pairSpace₂ Q m X α₀ α₁}
  arg := baseArgs Q ρ r₀ r₁ c 𝓡 𝓡₀ m
  set_sub _ _ hq := hq.2
  over_set _ _ U h := ⟨⟨U, h.1⟩, h.2⟩
  interior_mem _ _ hq q' hq' h1 h2 := by
    obtain ⟨⟨V, hV⟩, -⟩ := hq
    obtain ⟨U, A', h⟩ := id hq'
    exact ⟨⟨V, orbitOver_congr_interior hV h1 h2 h.second_mem⟩, hq'⟩
  over_interior _ _ _ hq q' hq' h1 h2 := by
    obtain ⟨U, A', h⟩ := id hq'
    exact ⟨orbitOver_congr_interior hq.1 h1 h2 h.second_mem, hq'⟩
  gauge_mem _ _ hq w hw h := ⟨hq.1.elim fun U hU => ⟨supportGauge U w, gauge_mem_orbitOver hU hw⟩, h⟩
  over_gauge _ _ _ hq _ hw h := ⟨gauge_mem_orbitOver hq.1 hw, h⟩
  trivial_arg X := mem_baseArgs (P := trivialData hG m X) (.inr rfl)
  arg_interior _ _ _ := fun ⟨w, hw, P, hP, h1, h2, h3⟩ _ h1' h2' =>
    have h := gaugePair_congr_interior w h1' h2'
    ⟨w, hw, P, hP, h.1.trans h1, fun b hb => (h.2 b hb).trans (h2 b hb), h3⟩
  move_mem X hX q U := fun ⟨w, hw, P, hP, h1, h2, h3⟩ A' hR A ψ hA hψ hF hψ1 hψ2 A'' h4 => by
    have hB : IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X P := hP.elim id fun e => e ▸ htr X hX
    have hh := hn.min_le
    have hM : IsMoveField Q m X (supportedConfigValue S (fineSet S X) U) (c * r₀) A ψ :=
      ⟨hA, hψ, ⟨hF.sup.trans hh, hF.grad.trans hh, hF.holder.trans hh⟩, hψ1.trans hh, hψ2.trans hh⟩
    have eU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → P.U μ x = (supportedConfigValue S (fineSet S X) U).gauge w μ x := fun μ x hx => by
      rw [← supportedConfigValue_restrict_apply X P.U μ x hx, ← h3]
      exact supportedConfigValue_restrict_apply X _ μ x hx
    obtain ⟨e1, e2⟩ := gaugePair_movedPair hG q A ψ fun x => hComplex (hw x)
    obtain ⟨B, hBr⟩ := hgr X _ _ _ h4 w hw
    have hrep : PairSpaceRep Q m X α₀ α₁ α₀ (movedPair S hG (gaugePair S w q) (AdF1 w A) (AdF0 w ψ)) (restrictSupport S (fineSet S X) P.U) B := by
      rw [← h3]
      have hman := pairSpace₂_manifold hComplex ⟨U, A', hR⟩
      have hV : ∀ μ x, pairConfig S (gaugePair S w q) μ x ∈ G.complexified := pairConfig_mem S fun b =>
        G.complexified.mul_mem (G.complexified.mul_mem (hComplex (hw _)) (pairConfig_mem S (fun b => (hman b).1) _ _))
          (G.complexified.inv_mem (hComplex (hw _)))
      refine hBr.congr_interior e1.symm (fun b hb => (e2 b hb).symm) fun b => ?_
      show movedSecond S hG (pairConfig S (gaugePair S w q)) (formValue S X (gaugePair S w q).2) (AdF1 w A) (AdF0 w ψ) b.val.1 b.val.2 ∈ G.lieC
      rw [movedSecond_eq, formValue_on S _ b.2, gaugePair_snd]
      exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (GaugeGroup.Ad_mem_lieC_of_mem (hw _) (hman b).2)
        ((G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
          (GaugeGroup.Ad_mem_lieC hG (hV _ _) (GaugeGroup.Ad_mem_lieC_of_mem (hw _) (hψ _))) (GaugeGroup.Ad_mem_lieC_of_mem (hw _) (hψ _))))) ((G.lieCSubmodule hG).sub_mem
          (current_mem (aC S) hG (expMul_mem (aC S) hG hV fun μ x => GaugeGroup.Ad_mem_lieC_of_mem (hw x) (hA μ x)) _ _)
          (current_mem (aC S) hG hV _ _))
    obtain ⟨P', F', hF', hq1, hq2, hU', -⟩ :=
      hB.move_mem hComplex hn h1 h2 (hM.gauge hn.scale hn.torus hw eU) hrep
    exact ⟨⟨w, hw, P', F', hF', e1.trans hq1, fun b hb => (e2 b hb).trans (hq2 b hb), h3.trans hU', B, hBr⟩,
      _, A'', h4⟩

/-- **The bases are arguments of the class**, with their gauge fields. -/
theorem IsMoveBase.mem_arg {X : Set Torus} (hComplex : G.carrier ≤ G.complexified)
    (hn : IsDerivedNumbers S N ρ r₀ r₁ c m α₀ α₁)
    (hgr : RepGauge Q m α₀ α₁)
    (htr : ∀ X, IsLocDomain S m X → IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X (trivialData hG m X)) {P : PairData S N}
    (hP : IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X P) :
    (restrictPair S X P.Ub P.J, restrictSupport S (fineSet S X) P.U) ∈ (derivedDomain 𝓡 𝓡₀ hComplex hn hgr htr).arg X :=
  mem_baseArgs (.inl hP)

/-- **The restriction of a real root of the first two forms** to an interior domain of the scale `m` is a base of the moves, if its gauge field satisfies (E2)
with the number `θ` and its restriction is a representative of `𝔘^c_m(X̂; α₀, α₁)` over it (`lem:minimiser-moves`). -/
theorem isMoveBase_of_root {X : Set Torus} (hComplex : G.carrier ≤ G.complexified)
    (hn : IsDerivedNumbers S N ρ r₀ r₁ c m α₀ α₁) {rt : Root S N} (hrt : rt ∈ 𝓡₀)
    {Ω : ℕ → Set Torus} (hb : IsBelow rt.P m Ω X) (hint : (rt.P.restrict m Ω X).IsInterior) (hsep : (rt.P.restrict m Ω X).IsSeparated)
    (hU : ∀ μ x, rt.P.U μ x ∈ G.carrier) (hUb : rt.P.Ub = rt.P.U) (hW : rt.W = rt.P.U) (hJ : ∀ μ x, rt.P.J μ x ∈ G.lie)
    (hreg : IsLayerRegular hG S ρ.Kreg (fun i => 1 / 16 * ρ.reg i) rt.P)
    (hE2 : LayerGauges S G Q.Br Ω m X (fun _ => ρ.θ * r₀) rt.P.U) {A' : XBonds S X → Mat}
    (hrep : PairSpaceRep Q m X α₀ α₁ α₀ (restrictPair S X rt.P.Ub rt.P.J) (restrictSupport S (fineSet S X) rt.P.U) A') :
    IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X (rt.P.restrict m Ω X) := by
  obtain ⟨F, h, -⟩ := exists_joined_of_real (𝓡 := 𝓡) hComplex hn.valid hn.scale hn.torus hrt hb hint hsep hU hUb hW hJ hreg hE2 hrep hn.α₀_le hn.α₁_le
  exact .root F h

/-- **The background is an argument of the class** on the interior domains, where it satisfies (E2) with the number `θ` and is a representative of the
space (`prop:localised-action`, the last paragraph). -/
theorem background_mem_arg {X : Set Torus} (hComplex : G.carrier ≤ G.complexified)
    (hn : IsDerivedNumbers S N ρ r₀ r₁ c m α₀ α₁)
    (hgr : RepGauge Q m α₀ α₁)
    (htr : ∀ X, IsLocDomain S m X → IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X (trivialData hG m X)) {rt : Root S N} (hrt : rt ∈ 𝓡₀) {U : Cfg}
    (hPb : rt.P.Ub = U) (hPJ : rt.P.J = current (aC S) hG U) (hPU : rt.P.U = U) (hW : rt.W = U) (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hreg : IsLayerRegular hG S ρ.Kreg (fun i => 1 / 16 * ρ.reg i) rt.P) {Ω : ℕ → Set Torus}
    (hb : IsBelow rt.P m Ω X) (hint : (rt.P.restrict m Ω X).IsInterior) (hsep : (rt.P.restrict m Ω X).IsSeparated)
    (hE2 : LayerGauges S G Q.Br Ω m X (fun _ => ρ.θ * r₀) U)
    {A' : XBonds S X → Mat} (hrep : PairSpaceRep Q m X α₀ α₁ α₀ (currentPair S hG X U) (restrictSupport S (fineSet S X) U) A') :
    (currentPair S hG X U, restrictSupport S (fineSet S X) U) ∈ (derivedDomain 𝓡 𝓡₀ hComplex hn hgr htr).arg X := by
  subst hPU
  have h := (isMoveBase_of_root (𝓡 := 𝓡) hComplex hn hrt hb hint hsep hU hPb hW (fun μ x => by rw [hPJ]; exact current_mem_lie hG (a0 S) hU μ x) hreg hE2
    (by rw [hPb, hPJ]; exact hrep)).mem_arg hComplex hn hgr htr
  have e : restrictPair S X (rt.P.restrict m Ω X).Ub (rt.P.restrict m Ω X).J = currentPair S hG X rt.P.U :=
    congrArg₂ (restrictPair S X) hPb hPJ
  rwa [e] at h

/-- **A family of terms on the pairs of the constructions is a family of old terms** (`prop:pairs-machinery`): the statements of Section 11 which are
proved for `OldFamily` hold for it. -/
def TermsOn.toOldFamily {E₀ κ : ℝ} (T : TermsOn Q m (orbitOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁) E₀ κ) (hComplex : G.carrier ≤ G.complexified)
    (hn : IsDerivedNumbers S N ρ r₀ r₁ c m α₀ α₁) (hgr : RepGauge Q m α₀ α₁)
    (htr : ∀ X, IsLocDomain S m X → IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X (trivialData hG m X)) : OldFamily Q m α₀ α₁ E₀ κ where
  dom := derivedDomain 𝓡 𝓡₀ hComplex hn hgr htr
  E := T.E
  holo X hX z hz d c' r' f hf U hmem := by
    have e : RetainedSmallField.polydisc c' r' = WilsonLoop.polydisc c' r' := by
      ext w
      simp only [RetainedSmallField.polydisc, WilsonLoop.polydisc, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball, dist_eq_norm]
    rw [e] at hf hmem ⊢
    exact T.holo X hX z hz U ⟨d, c', r', f⟩ (Set.mem_univ _) hf fun w hw => ⟨(hmem w hw).1.1, (hmem w hw).2⟩
  gauge_inv X hX z hz q hq h1 h2 w hw := T.gauge_inv X hX z hz q hq.1 h1 h2 w hw (hq.1.elim fun U hU => ⟨supportGauge U w, gauge_mem_orbitOver hU hw⟩)
  bound X hX z hz q hq := T.bound X hX z hz q hq.1
  sum_covariant hm := by
    obtain ⟨ε, hε, h1⟩ := T.sum_covariant hm
    exact ⟨ε, hε, fun r B hB hBn U hU hX hrX => h1 r B hB hBn U hU (fun X hXd => (hX X hXd).1) fun X hXd => (hrX X hXd).1⟩
  grid_covariant t ht X hX hsm z hz q U hq htq := T.grid_covariant t ht X hX hsm z hz q U hq.1 htq.1
  perm_covariant P hP X hX z hz q U hq h1 h2 hPq := T.perm_covariant P hP X hX z hz q U hq.1 h1 h2 hPq.1
  interior_local X hX z hz q hq q' hq' h1 h2 := T.interior_local X hX z hz q hq.1 q' hq'.1 h1 h2

/-- **The trivial pair is a base of the moves** on every domain of the scale `m`, if the trivial pair on the torus is a root (`lem:space-pairs`). -/
theorem isMoveBase_trivial (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {S : SeqDom} {Q : PairSetting hG S} (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hMc : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {m k : ℕ}
    {α₀ α₁ : ℝ} (hn : IsDerivedNumbers S N ρ r₀ r₁ c m α₀ α₁) (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) {rt : Root S N} (hrt : rt ∈ 𝓡₀)
    (hP : rt.P = trivialData hG k Set.univ) (hrW : rt.W = 1) (hm : m ≤ k) (X : Set (Tor (ellT S.L S.mT))) :
    IsMoveBase Q ρ r₀ r₁ c 𝓡 𝓡₀ m X (trivialData hG m X) := by
  obtain ⟨P, W, R, WR⟩ := rt
  obtain rfl : P = trivialData hG k Set.univ := hP
  exact isMoveBase_of_root (Ω := fun _ => Set.univ) (AverageHolo.carrier_le_complexified G hGc hconn) hn hrt ⟨hm, rfl, fun _ _ => subset_rfl, fun _ _ => subset_rfl, subset_univ X⟩
    (fun _ _ _ _ => mem_univ _) ⟨rfl, fun _ _ _ _ _ _ => mem_univ _⟩ (fun _ _ => G.carrier.one_mem) rfl hrW
    (fun μ x => current_mem_lie hG (a0 S) (fun _ _ => G.carrier.one_mem) μ x)
    (isLayerRegular_one hn.valid.one_le_Kreg (fun l => mul_nonneg (by norm_num) (hn.valid.reg_nonneg l)) rfl)
    (layerGauges_trivial (zero_le_one.trans Q.one_le_Br) fun _ =>
      mul_nonneg (le_trans (by norm_num) hn.valid.half_le) (hn.valid.ρ₀_nonneg 0))
    (trivial_pairSpaceRep G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hMc m X α₀ α₁ hα₀ hα₁)

end CoreLean.WilsonLoop

end
