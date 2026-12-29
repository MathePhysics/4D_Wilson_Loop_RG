module

public import CoreLean.WilsonLoop.Core.RegionInnerExist
public import CoreLean.WilsonLoop.Core.RegionInside
public import CoreLean.WilsonLoop.Core.RegionWeights
public import CoreLean.WilsonLoop.Core.RegionObjsExist

@[expose] public section

/-!
# The Numbers `P(X)` of a Region Exist

* `HasPart.comp`, `HasPart.congr_args`: a part for the fields of a map, and at other arguments which agree with the given ones where the part reads them.
* `StepRegionNums`: the conditions on the numbers for the terms of a region.
* `TorusStep.exists_regionPolymers`: **the numbers `P(X)` of a region exist** (Core, the proof of `thm:step-density`): the function under the integral, the values of the `P(X)` outside `Ω_{n+1}` and
  inside `Λ_{n+1}`, and the `P(X)` as parts of a boundary term.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}


/-! ### The arguments of a part -/

section Args

variable {n j : ℕ} [NeZero n] {P : Type*} {Y W A : Finset (Site n)} {Rb : Fin j → Set (Fin 4 × Site n)} {𝒜 : ScaleForms N n → P → Set (BdArgs N n j Y)} {Ω₁ Ω₂ : Type*}
  {F : Ω₁ → ScaleForms N n} {p : Ω₁ → P} {t t' : Ω₁ → BdArgs N n j Y} {free : Prop} {z : Ω₁ → ℂ} {b : ℝ}

omit [CompactSpace G.carrier] in
/-- A part for a family of fields is one for the fields of a map to this family. -/
theorem HasPart.comp (h : HasPart G W Rb A 𝒜 F p t free z b) (g : Ω₂ → Ω₁) : HasPart G W Rb A 𝒜 (fun y => F (g y)) (fun y => p (g y)) (fun y => t (g y)) free (fun y => z (g y)) b := by
  obtain ⟨Dat, val, h1, h2, h3, h4⟩ := h
  exact ⟨Dat, val, h1, h2, fun y => h3 (g y), h4⟩

omit [CompactSpace G.carrier] in
/-- **A part has the same values at two real arguments which agree where it reads them**, if both lie in the set of the arguments. -/
theorem HasPart.congr_args (h : HasPart G W Rb A 𝒜 F p t free z b) (hF : ∀ ω i μ x, F ω i μ x ∈ G.lie) (ht : ∀ ω, t ω ∈ 𝒜 (F ω) (p ω)) (hr : ∀ ω, (t ω).Real G) (ht' : ∀ ω, t' ω ∈ 𝒜 (F ω) (p ω))
    (ha : ∀ ω, BdArgs.Agree W Rb (t ω) (t' ω)) : HasPart G W Rb A 𝒜 F p t' free z b := by
  obtain ⟨Dat, val, h1, h2, h3, h4⟩ := h
  exact ⟨Dat, val, h1, h2, fun ω => (h1.gauge (F ω) (p ω) (hF ω) (t ω) (h2 _ _ (ht ω)) (hr ω) 1 (fun _ => G.carrier.one_mem) (t' ω) (h2 _ _ (ht' ω)) ((BdArgs.gauge_one (t ω)).symm ▸ ha ω)).trans (h3 ω), h4⟩

omit [CompactSpace G.carrier] in
/-- A representative of an argument represents every argument which agrees with it on the support. -/
theorem RepArgs.Represents.congr_agree {a : ℂ} {x : RepArgs N n j} {s s' : BdArgs N n j Y} (k : x.Represents G a W s) (ha : BdArgs.Agree W Rb s s') (hrh : s.2 = s'.2) : x.Represents G a W s' :=
  ⟨k.U_mem, k.A_mem, k.K_mem, k.ψ_mem, k.p_mem, k.skew, k.small, fun b hb => (ha.U b hb).symm.trans (k.eq_U b hb), fun b hb hi => (ha.J b hb hi).symm.trans (k.eq_J b hb hi),
    k.eq_r.trans (congrArg Prod.fst hrh), k.eq_h.trans (congrArg Prod.snd hrh)⟩

omit [CompactSpace G.carrier] in
/-- **Two gauge fields which agree near a set have the same bonds and currents on it**, also on an equal lattice. -/
theorem cast_eq_of_eqOnBondsIn {m m' : ℕ} [NeZero m] [NeZero m'] (e : m = m') (a : ℂ) (hG : G.LieInput) {X : Finset (Site m)} {U U' : Config N m} (h : EqOnBondsIn (siteNbhd X 1) U U') {b : Fin 4 × Site m'}
    (hb : b ∈ bondsIn (X.image (Site.cast e))) :
    Config.cast e U b.1 b.2 = Config.cast e U' b.1 b.2 ∧ _root_.CoreLean.current a hG (Config.cast e U) b.1 b.2 = _root_.CoreLean.current a hG (Config.cast e U') b.1 b.2 := by
  subst e
  have hid : X.image (Site.cast rfl) = X := (Finset.image_congr fun x _ => rfl).trans Finset.image_id
  rw [hid] at hb
  have k := PairOn.ofCurrent_congr a hG h
  exact ⟨congrFun (congrArg PairOn.U k) ⟨b, hb⟩, congrFun (congrArg PairOn.J k) ⟨b, hb⟩⟩

end Args

section Notation

set_option quotPrecheck false in
set_option hygiene false in
local notation "S₀" => refStep T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => stepLabel T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "eN" => (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0
set_option quotPrecheck false in
set_option hygiene false in
local notation "kR" => C.R (n + 1) / 8 + 1
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sbn" => (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds


variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hn₀ : n ≤ Φ.D₀.toSeqDom.k}


/-- **The conditions on the numbers for the terms of a region**: those of the fields, of the operators, of the inner integral, and of one choice of the numbers of the walks. -/
structure StepRegionNums [ConnectedSpace G.carrier] {Φ : StepFrame C G} (𝒲 : StepWorld Φ) {n : ℕ} (hk : n < C.k) (b : ℝ) : Prop where
  fields : RegionFieldNums 𝒲 n
  objs : RegionObjsNums 𝒲
  inner : RegionInnerNums 𝒲
  nums : ∃ u : RegionNums, u.IsGood 𝒲 hk b ∧ (∃ Bb εb η, RegionWalkNums 𝒲 n u Bb εb η) ∧ RegionWeightNums 𝒲 n u

variable [ConnectedSpace G.carrier] {b : ℝ}

namespace RegionObjs

variable [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)}
  {ω₀ : goodFields f h.split.reference Ω R Λ t' Q} {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

local notation "𝗍" => Φ.s.ϑ n / Φ.s.g n

omit [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] in
/-- **The background and the background on the support agree where the boundary terms read them.** -/
theorem agree_background (h : IsRegionStep 𝒲 D f T t' Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q) (X : Finset (C.pi (n + 1) hk).Idx)
    (Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 (S₀).seqDom))) (hb' : Fin (n + 1) → Form1 N (SequenceAverages.N0 (S₀).seqDom)) :
    BdArgs.Agree (S₀).labelSites Rb
      ((PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((S₀).termSites kR X) (Config.cast eN (fieldStep h.split.reference y.1).supportBackground.toConfig), 1, hb') : BdArgs N _ (n + 1) ((S₀).termSites kR X))
      (PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((S₀).termSites kR X) (Config.cast eN (fieldStep h.split.reference y.1).background.toConfig), 1, hb') := by
  have hn : ∀ x ∈ siteNbhd (ℓn).support 1, x ∈ (fieldStep h.split.reference y.1).W.sites := fun x hx => by
    obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hx
    exact h.support ((ℓn).mem_supportPlus_of_mem_support hz (hxz.trans (Nat.mul_pos (pow_pos C.L_pos _) C.L_pos)))
  have he : EqOnBondsIn (siteNbhd (ℓn).support 1) (fieldStep h.split.reference y.1).supportBackground.toConfig (fieldStep h.split.reference y.1).background.toConfig := fun b hb =>
    congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) ((fieldStep h.split.reference y.1).supportBackground_apply (hn _ (mem_bondsIn.1 hb).1) (hn _ (mem_bondsIn.1 hb).2))
  have k := fun (b : Fin 4 × Site (SequenceAverages.N0 (S₀).seqDom)) (hb : b ∈ bondsIn ((S₀).termSites kR X ∩ (S₀).labelSites)) =>
    cast_eq_of_eqOnBondsIn eN (aC (S₀).seqDom) Φ.c.hG he (b := b) (bondsIn_mono Finset.inter_subset_right hb)
  exact ⟨fun b hb => (k b.1 hb).1, fun b hb _ => (k b.1 hb).2, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **The numbers of a part at the backgrounds**: a part at the backgrounds on the support is a part at the backgrounds, on the set of the arguments of the new boundary terms. -/
theorem IsPart.background (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (hba : ba.IsGood) {X : Finset (C.pi (n + 1) hk).Idx} {v : goodFields f h.split.reference Ω R Λ t' Q → ℂ} {B : ℝ}
    (hv : o.IsPart X v B) :
    HasPart G (S₀).labelSites ((S₀).readRecs Sbn kR X) (((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN))
      (stepSet Φ.c.hG (S₀).seqDom (S₀).labelSites ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.θ ((S₀).outerRecs Λ ba.hmw ba.hC)
        (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * 𝗍) (Φ.K₂ * 𝗍) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC) univ
        ((S₀).newDomain Φ.Pd kR (fun i => Φ.c.fR * Φ.c.α₀ i) (fun i => Φ.c.fR * Φ.c.α₁ i) (fun X => ba.oldDom (ba.𝒜r X) X) X))
      (Fl (Q := Q) (hT := h.split.reference)) (fun y => t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1))
      (fun y => (PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((S₀).termSites kR X) (Config.cast eN (fieldStep h.split.reference y.1).background.toConfig), 1, hb y)) ((ℓn).bdRelics (Fin.last n) X = ∅) v B := by
  have hu := ba.nums
  have kb := o.stepBg_of (h := h) hQ hba X (half_pos hu.parts.θ_pos) (half_pos hu.ε_pos)
  have hUG : ∀ y : goodFields f h.split.reference Ω R Λ t' Q, ∀ μ x, Config.cast eN (fieldStep h.split.reference y.1).background.toConfig μ x ∈ G.carrier := fun y μ x => by
    obtain ⟨z, rfl⟩ := exists_cast_eq (ℓn).toDomainSeq x
    rw [Config.cast_apply_cast]
    exact ((fieldStep h.split.reference y.1).background μ z).2
  have hbl : ∀ (y : goodFields f h.split.reference Ω R Λ t' Q) i μ x, hb y i μ x ∈ G.lie ∧ ‖hb y i μ x‖ < 2 * Φ.c.boundaryFieldRadius ((i : ℕ) + 1) := fun y i μ x => by
    obtain ⟨z, rfl⟩ := exists_cast_eq (ℓn).toDomainSeq x
    have k := h.boundaryFields_lt hQ y ht ((i : ℕ) + 1) μ z
    have hp := (𝒲.pn.field_mem ((i : ℕ) + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt (i.2.trans_le hk))).1
    have e : hb y i μ (z.cast eN) = (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background ((i : ℕ) + 1) μ z := Form1.cast_apply_cast ..
    rw [e]
    exact ⟨k.1, (k.2 (Nat.succ_pos _) (Nat.succ_le_of_lt (i.2.trans_le hk))).trans (by linarith only [hp])⟩
  have hFl : ∀ (y : goodFields f h.split.reference Ω R Λ t' Q) i μ x, Fl y i μ x ∈ G.lie := fun y i μ x => by
    obtain ⟨z, rfl⟩ := exists_cast_eq (ℓn).toDomainSeq x
    have e : Fl y i μ (z.cast eN) = cutForms (n + 1) (t.stepFluct Φ.c f T Ω R Λ y.1) i μ z := Form1.cast_apply_cast ..
    rw [e]
    exact cutForms_mem (h.fluct_mem_lie hQ y ht) i μ z
  have e1 : 2 * ba.u.ν₁ + ba.u.ε / 2 + ba.u.ε / 2 = 2 * ba.u.ν₁ + ba.u.ε := by ring
  have e2 : ba.u.γ₀ + ba.u.ε / 2 + ba.u.ε / 2 = ba.u.γ₀ + ba.u.ε := by ring
  have hm : ∀ (y : goodFields f h.split.reference Ω R Λ t' Q) (s : BdArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1) ((S₀).termSites kR X)),
      (RepArgs.ofBackground Φ.c.hG (aC (S₀).seqDom) (o.Dy y).U (hb y)).Represents G (aC (S₀).seqDom) (S₀).labelSites s → (∀ b, s.1.J b ∈ G.lieC) →
      s ∈ stepSet Φ.c.hG (S₀).seqDom (S₀).labelSites ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.θ ((S₀).outerRecs Λ ba.hmw ba.hC)
        (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * 𝗍) (Φ.K₂ * 𝗍) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC) univ
        (boundedArgs Φ.c.hG (S₀).seqDom ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.θ ((S₀).outerRecs Λ ba.hmw ba.hC)
          (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * 𝗍) (Φ.K₂ * 𝗍) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC) (ba.oldDom (ba.𝒜r X) X))
        (Fl y) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) := fun y s hs hJ => by
    have k := mem_stepSet_ofBackground (𝒬 := univ) (𝒟 := ba.oldDom (ba.𝒜r X) X) (F := Fl y) (p := t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (θ := ba.u.θ) (δ := fun l : Fin (n + 1) => 2 * Φ.c.boundaryFieldRadius (l + 1))
      G.isClosed_mats (kb.h_mem y) (kb.rep y).arg (half_pos hu.ε_pos) hu.parts.θ_pos (kb.outer y) (fun l e _ => (hbl y l e.1 e.2).2) ((kb.rep y).near.mono fun _ hz => hz.2.1) hs hJ (mem_univ _)
    rw [e1, e2] at k
    exact (stepSet_eq_boundedArgs G.isClosed_mats).subset k
  have hr : ∀ y : goodFields f h.split.reference Ω R Λ t' Q, (RepArgs.ofBackground Φ.c.hG (aC (S₀).seqDom) (o.Dy y).U (hb y)).Represents G (aC (S₀).seqDom) (S₀).labelSites
      ((PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((S₀).termSites kR X) (o.Dy y).U, 1, hb y) : BdArgs N _ (n + 1) _) := fun y => RepArgs.represents_ofBackground (kb.U_mem y) 𝒲.classes.complex
  have ha : ∀ y : goodFields f h.split.reference Ω R Λ t' Q, BdArgs.Agree (S₀).labelSites ((S₀).readRecs Sbn kR X)
      ((PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((S₀).termSites kR X) (o.Dy y).U, 1, hb y) : BdArgs N _ (n + 1) _)
      (PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((S₀).termSites kR X) (Config.cast eN (fieldStep h.split.reference y.1).background.toConfig), 1, hb y) := fun y => by
    rw [o.Dy_U y]
    exact agree_background h y X _ _
  have hJ : ∀ {U : Config N (SequenceAverages.N0 (S₀).seqDom)}, (∀ μ x, U μ x ∈ G.carrier) → ∀ b : bondsIn ((S₀).termSites kR X), (PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((S₀).termSites kR X) U).J b ∈ G.lieC :=
    fun hU b => current_mem_lieC _ Φ.c.hG (fun μ z => 𝒲.classes.complex (hU μ z)) _ _
  have k := HasPart.congr_args hv hFl (fun y => hm y _ (hr y) (hJ (kb.U_mem y)))
    (fun y => ⟨PairOn.isReal_ofCurrent Φ.c.hG (Complex.ofReal_im _) (kb.U_mem y), fun _ => G.carrier.one_mem, fun i μ x => (hbl y i μ x).1⟩)
    (fun y => hm y _ ((hr y).congr_agree (ha y) rfl) (hJ (hUG y))) ha
  exact HasPart.mono_set k fun F p s hs' => (stepSet_eq_boundedArgs (𝒟 := ba.oldDom (ba.𝒜r X) X) G.isClosed_mats).subset ⟨hs'.1, stepOpen_mono Set.inter_subset_left hs'.2⟩

end RegionObjs

/-- **The numbers `P(X)` of a region exist** (Core, the proof of `thm:step-density`). -/
theorem TorusStep.exists_regionPolymers (𝒯 : TorusStep 𝒲 hk Rf D) (h : IsRegionStep 𝒲 D f T t' Ω R Λ) (ht : Φ.IsStepTerm hn₀ Rf D t) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj))
    (hD : D.IsRealOnReal G (Φ.Sp.regularPairs Φ.c) Φ.Sp.derived n) (hgD : Φ.s.g n ^ 2 = D.coupling n ^ 2) (hcb : ∀ j < n, |(D.coupling j ^ 2)⁻¹ - (D.coupling (j + 1) ^ 2)⁻¹| ≤ b)
    (hN : StepRegionNums 𝒲 hk b) : Nonempty (RegionPolymers (f := f) 𝒯 T h.split.reference Ω R Λ h.newΛ_eq t') := by
  obtain ⟨hf, hon, hin, u, hu, ⟨Bb, εb, η, hw'⟩, hww⟩ := hN
  haveI : Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain) := ⟨RegionBase.isWide (T := T) (Ω := Ω) (R := R) (Λ := Λ) hu⟩
  have hL : (1 : ℝ) < C.L := by
    have h1 := 𝒲.L49
    have h2 := 𝒲.L_eq
    exact_mod_cast (by omega : 1 < C.L)
  have hne : {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ Φ.c.ᾱ₀}.Nonempty := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one 𝒲.ᾱ₀_pos (inv_lt_one_of_one_lt₀ hL)
    exact ⟨m, by rw [Set.mem_ofPred_eq, ← inv_pow]; exact hm.le⟩
  have hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ Φ.c.ᾱ₀} (sInf {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ Φ.c.ᾱ₀}) := ⟨Nat.sInf_mem hne, fun _ hm => Nat.sInf_le hm⟩
  obtain ⟨lam, hba⟩ := RegionBase.exists_isGood h ht hu hRf (sInf {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ Φ.c.ᾱ₀})
  let Q : Set (t.stepTermField Φ.c f T Ω R Λ) := {y | ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ}
  have hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ := fun _ hy => hy
  let ba := RegionBase.ofNums h ht hu (sInf {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ Φ.c.ᾱ₀}) lam
  let w := (stepLocalWeights ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m 𝒲.gap h.split.numbers.M_le h.newΛ_eq h.stateLocal t').toStepWeights h.newΛ_eq
  -- the function under the integral vanishes at the fields which are not good
  have h0 : ∀ y ∈ Q, y ∉ goodFields f h.split.reference Ω R Λ t' Q → t.stepTermIntegrand Φ.c f T
      h.split.reference Ω R t' Λ y = 0 := fun y hy hy' => by
    have k := exists_stepTermIntegrand_eq_weight_smul.choose_spec.2 ba.A ba.γr_nonneg
        ba.innerSet_subset ba.u.m 𝒲.gap ht.isTerm ht.axial ht.weight_one h.stateLocal
        h.split.reference h.split.isBoundaryChange 𝒲.fieldClose 𝒲.c_bc_le h.split.numbers
      (h.split.outer Ω) h.split.threshold h.split.threshold_le h.R_sub h.newΛ_eq h.Λ_sub (D := D) (by rw [h.g_eq, hgD]) (𝒲.thr_small n hk).1 (𝒲.thr_small n hk).2 (hQ y hy)
      (fun h1 h2 h3 h4 h5 => absurd ⟨hy, h1, h2, h3, h4, h5⟩ hy') (fun h1 h2 h3 h4 h5 => absurd ⟨hy, h1, h2, h3, h4, h5⟩ hy')
      (fun h1 h2 h3 h4 h5 => absurd ⟨hy, h1, h2, h3, h4, h5⟩ hy') (𝒥 := 0) (fun h1 h2 h3 h4 h5 => absurd ⟨hy, h1, h2, h3, h4, h5⟩ hy')
    rw [k, IsRegionStep.weight_eq_zero (h := h) ba hy hy', mul_zero, zero_smul]
  have hin' : ∀ y ∈ stepNewHistory h.split.reference t' Q, y ∈ goodFields f h.split.reference Ω R Λ
      t' Q := fun y hy => by
    obtain ⟨h1, h2⟩ := mem_of_mem_stepNewHistory hy
    by_contra h3
    exact h1 (h0 y h2 h3)
  -- the numbers at the good fields
  obtain ⟨cd, P, hval, hout, hins, hpart⟩ : ∃ (cd : ℝ) (P : goodFields f h.split.reference Ω R Λ t' Q → Finset (C.pi (n + 1) hk).Idx → ℂ),
      (∀ y : goodFields f h.split.reference Ω R Λ t' Q, t.stepTermIntegrand Φ.c f T
          h.split.reference Ω R t' Λ y.1 =
        (Φ.c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock Φ.c f T Ω R Λ y.1) * ((w.total h.newΛ_eq y.1 : ℝ≥0) : ℝ)) •
          Complex.exp (t.exponentAt Φ.c D (t.stepTermBase Φ.c f T Ω R Λ y.1) (fieldStep h.split.reference y.1).background +
            ∑ X ∈ domains (C.pi (n + 1) hk).num, ((P y X).re : ℂ) + (stepExponentConstant T Ω cd : ℝ))) ∧
      (∀ y X, IsConn X → Disjoint ((C.pi (n + 1) hk).unionSites X) ((C.r (n + 1) hk).unionSites (Ω : Finset _)) → P y X = 0) ∧
      (∀ y X, IsConn X → (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (shrink 1 Λ) →
        ((P y X).re : ℂ) = ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X),
            (𝒯.E + 𝒯.Eg) X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep h.split.reference
            y.1).background.toConfig) z +
          𝒯.Rn X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep h.split.reference y.1).background.toConfig)) ∧
      ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), HasPart G (S₀).labelSites ((S₀).readRecs Sbn kR X) (((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN))
        (stepSet Φ.c.hG (S₀).seqDom (S₀).labelSites ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.θ ((S₀).outerRecs Λ ba.hmw ba.hC)
          (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * (Φ.s.ϑ n / Φ.s.g n)) (Φ.K₂ * (Φ.s.ϑ n / Φ.s.g n)) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC) univ
          ((S₀).newDomain Φ.Pd kR (fun i => Φ.c.fR * Φ.c.α₀ i) (fun i => Φ.c.fR * Φ.c.α₁ i) (fun X => ba.oldDom (ba.𝒜r X) X) X))
        (RegionObjs.Fl (Q := Q) (hT := h.split.reference)) (fun y => t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1))
        (fun y => (PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((S₀).termSites kR X) (Config.cast eN (fieldStep h.split.reference y.1).background.toConfig), 1, RegionObjs.hb y))
        ((ℓn).bdRelics (Fin.last n) X = ∅) (fun y => P y X)
        ((Real.exp (2 * Φ.c.κ) * stepE₀ 𝒲.𝔫.F (Module.finrank ℝ (JacReal.VR Φ.c.hG)) C.L C.eM Φ.c.κ + 6 * ba.u.β) * Real.exp (-(9 / 8 * Φ.c.κ * (C.pi (n + 1) hk).linSize X))) := by
    by_cases hne : (goodFields f h.split.reference Ω R Λ t' Q).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      obtain ⟨o⟩ := RegionObjs.exists_ofNums h ht hu hon hRf 𝒯 hQ ⟨y₀, hy₀⟩ hNt lam
      obtain ⟨i, hi⟩ := o.exists_isGoodInner (h := h) hQ hba hon hin hww
      have hP := fun y => o.isInnerPot (h := h) hQ y i hba hcb hi
      obtain ⟨cd, hcd⟩ := o.exists_cd (h := h) i hi
      exact ⟨cd, o.polymer i hP, fun y => o.integrand_eq (h := h) hQ y hww i hba hcb hD hgD hf hw' hi hP (hcd y), fun y X hX hXΩ => o.outside_eq (h := h) hQ y hba i hi hP hX hXΩ,
        fun y X hX hXΛ => o.inside_eq (h := h) hQ y hba 𝒯 hRf h.R_sub h.Λ_sub i hi hP hX hXΛ, fun X hX => RegionObjs.IsPart.background (h := h) o hQ hba (o.part (h := h) i hQ hba hcb hP hi hX)⟩
    · have hem : IsEmpty (goodFields f h.split.reference Ω R Λ t' Q) := ⟨fun y => hne ⟨y.1, y.2⟩⟩
      exact ⟨0, fun _ _ => 0, fun y => hem.elim y, fun y => hem.elim y, fun y => hem.elim y, fun X _ =>
        HasPart.congr (HasPart.zero _ _ _ _ _ _ _ _ _) (fun y => hem.elim y) (mul_nonneg hu.bP_nonneg (Real.exp_pos _).le)⟩
  exact ⟨{
    w := w
    Q := Q
    ae_mem := IsRegionStep.ae_mem h ht
    cd := cd
    Pt := fun y X => if hy : y ∈ goodFields f h.split.reference Ω R Λ t' Q then ((P ⟨y, hy⟩ X).re : ℂ) else 0
    Pc := fun y X => if hy : y ∈ goodFields f h.split.reference Ω R Λ t' Q then P ⟨y, hy⟩ X else 0
    value := fun y hy => by
      by_cases hg : y ∈ goodFields f h.split.reference Ω R Λ t' Q
      · simp only [dite_eq_left hg]
        exact hval ⟨y, hg⟩
      · exact (h0 y hy hg).trans ((congrArg (fun c : ℝ => c • _) (IsRegionStep.weight_eq_zero (h := h) ba hy hg)).trans (zero_smul ℝ _)).symm
    Pt_eq := fun y hy X => by simp only [dite_eq_left (hin' y hy)]
    outside := fun y hy X hX hXΩ => by
      simp only [dite_eq_left (hin' y hy)]
      rw [hout ⟨y, hin' y hy⟩ X hX hXΩ, Complex.zero_re, Complex.ofReal_zero]
    inside := fun y hy X hX hXΛ => by
      simp only [dite_eq_left (hin' y hy)]
      exact hins ⟨y, hin' y hy⟩ X hX hXΛ
    hmw := ba.hmw
    hC := ba.hC
    θ := ba.u.θ₀
    θ' := ba.u.θ
    t₀ := ba.u.t₀
    ν₁ := ba.u.ν₁
    γ₀ := ba.u.γ₀
    ε := ba.u.ε
    θ_nonneg := hu.θ₀_nonneg
    θ_lt := hu.θ₀_lt
    ε_pos := hu.ε_pos
    rotation_le := hu.rotation_le
    τr_le := hu.τr_le
    ρ₁_le := hu.ρ₁_le
    ρ₀_le := hu.ρ₀_le
    ν₁_lt := hu.ν₁_lt
    t₀_le := hu.t₀_le
    𝒟₀ := fun X => ba.oldDom (ba.𝒜r X) X
    pending_free := hba.pending_free
    good := hba.good
    outer := hba.outer
    read := hba.read
    bP := Real.exp (2 * Φ.c.κ) * stepE₀ 𝒲.𝔫.F (Module.finrank ℝ (JacReal.VR Φ.c.hG)) C.L C.eM Φ.c.κ + 6 * ba.u.β
    part := fun X hX => ((hpart X hX).comp fun y : stepNewHistory h.split.reference t' Q => ⟨y.1,
        hin' y.1 y.2⟩).congr
      (fun y => by simp only [dite_eq_left (hin' y.1 y.2)]) le_rfl
    bP_nonneg := hu.bP_nonneg
    bP_le := hu.bP_le }⟩

end Notation

end CoreLean.WilsonLoop

end
