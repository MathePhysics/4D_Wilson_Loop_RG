module

public import CoreLean.WilsonLoop.Core.LocalTermsTheorem

/-!
# The pair which a term reads at the third configuration

Core, `prop:chain-membership`(ii), (iii): a term of the scale `j` of the old action is defined at the pairs of `𝔈_j(X; θρ)`, and, if a step has created it, at those of `𝔈_j(X; ρ)`. This file
states what a configuration has to satisfy to be read by such a term (`StepFrame.IsReadPair`), and proves that the terms are defined there: the `𝐑`-terms (`mem_rTerm`), the boundary terms which a
step creates (`mem_boundaryTerm`), and the boundary and relic terms of a density (`mem_oldTerm`). The last depend on the pending variables of relic regions and are required near their anchors only at the
pairs which leave the room of a rotation and whose field of the move is small (`eq:anchor-move`); the field of the move of the pair here is zero, so that the room remains.
-/

@[expose] public section

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField PairConcrete WalkFamilies
open Cubes CubeGrid CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

omit [NeZero N] in
/-- The interior bonds of a set and of its image on a lattice whose size is written differently. -/
theorem mem_innerBondsIn_cast {m m' : ℕ} [NeZero m] [NeZero m'] (e : m = m') {Y : Finset (Site m)} {Y' : Finset (Site m')} (hY : Y' = Y.image (Site.cast e)) {b : Fin 4 × Site m'}
    (hb : b ∈ innerBondsIn Y') : ((b.1, b.2.cast e.symm) : Fin 4 × Site m) ∈ innerBondsIn Y := by
  subst e
  have h1 : Y' = Y := hY.trans Finset.image_id
  subst h1
  exact hb

namespace StepFrame

variable (Φ : StepFrame C G)

/-- **The configuration `R` with its current is read by a term of the scale `j` through the pair `P`**, with the support `X` and the label `ℓ`: over `X ∩ W` it is the pair `(R, J(R))` of the pair `P` with the domains
`Ω_l`, `l ≤ j`, of the label, which is joined to real pairs in the set of the size `s`, whose gauge field is regular near `X`, and which leaves the room of a rotation near the anchors of the
regions `𝒬`. -/
abbrev ReadsPairData (ℓ : Label C n) (s : PairSize) (𝒬 : Finset (ℕ × Finset (Site C.size))) (j : ℕ) (X : Finset (Site C.size)) (R : Config N C.size) (P : PairData Φ.D₀.toSeqDom N) : Prop :=
  P.j = j ∧ (∀ l ≤ j, P.Ω l = C.toScales.toTorus (ℓ.Ω l)) ∧ P.X = C.toScales.toTorus (X ∩ ℓ.support) ∧ PairData.IsJoined Φ.Q₀ Φ.ρ Φ.roots s P ∧
    IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr j P.Ω
      (extSet Φ.D₀.toSeqDom (C.toScales.toTorus X) (24 * ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j)) ∩
        latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)))) P.U ∧
    P.HasRoom Φ.Q₀ Φ.ρ n (Φ.ρ.θ * Φ.ρ.β / 8) {z | ∃ q ∈ 𝒬, z ∈ anchorSites Φ.D₀ Φ.Da q} ∧
    (∀ b ∈ bondsIn (X ∩ ℓ.support), R b.1 b.2 = P.Ub b.1 (b.2.cast Φ.D₀.size_eq_N0)) ∧
    ∀ b ∈ innerBondsIn (X ∩ ℓ.support), current (C.spacing 0 : ℂ) Φ.c.hG R b.1 b.2 = P.J b.1 (b.2.cast Φ.D₀.size_eq_N0)

/-- **The configuration `R` with its current is read by a term of the scale `j`** with the support `X` and the label `ℓ`, through some pair. -/
def IsReadPair (ℓ : Label C n) (s : PairSize) (𝒬 : Finset (ℕ × Finset (Site C.size))) (j : ℕ) (X : Finset (Site C.size)) (R : Config N C.size) : Prop :=
  ∃ P : PairData Φ.D₀.toSeqDom N, Φ.ReadsPairData ℓ s 𝒬 j X R P

variable {Φ}

/-- **An `𝐑`-term which is defined at the joined pairs of the size `s` is defined at a configuration which it reads** (`prop:chain-membership`(ii), (iii)), on a domain in the region `Λ_j` of the label. -/
theorem IsReadPair.mem_rTerm {ℓ : Label C n} (f : ℓ.Formation) (hR24 : ∀ i ≤ n, 24 ≤ C.R i) (hRM : 3 * (C.L : ℝ) ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ)) {s : PairSize} {𝒬 : Finset (ℕ × Finset (Site C.size))} {j : ℕ} (hj : j ≤ n) {hjk : j ≤ C.k}
    {Ro : RTermFamily N (C.pi j hjk)} {𝔘 : (X : Finset (C.pi j hjk).Idx) → Set (PairOn N (Ro.sites X))} {r : CubeGrid C.size} {ϱ κ : ℝ} (hRo : Ro.IsBounded G 𝔘 r ϱ κ)
    (hd : Ro.IsDefinedOnDeep Φ.D₀ Φ.Q₀ Φ.ρ Φ.roots s) {X : Finset (C.pi j hjk).Idx} (hX : IsConn X) (hΛ : Ro.sites X ⊆ ℓ.Λ j) (hW : Ro.sites X ⊆ ℓ.support) {R : Config N C.size}
    (h : Φ.IsReadPair ℓ s 𝒬 j (Ro.sites X) R) : PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG (Ro.sites X) R ∈ Ro.domain X := by
  obtain ⟨P, hPj, hPΩ, hPX, ⟨F, hF⟩, -, -, hU, hJ⟩ := h
  rw [Finset.inter_eq_left.2 hW] at hPX hU hJ
  have hint : P.IsInterior := fun x hx z hz => by
    rw [hPX] at hx
    rw [hPj] at hz ⊢
    rw [hPΩ j le_rfl]
    exact f.mem_Ω_of_dist_le hR24 hj Φ.D₀ (Scales.toTorus_mono hΛ hx) hz
  have hsep : P.IsSeparated := PairData.IsSeparated.of_seq (S := Φ.D₀.toSeqDom) hRM hjk hPj (Ω := ℓ.toDomainSeq.toSeqDom.Ω) hPΩ ℓ.toDomainSeq.toSeqDom.Ω_zero ℓ.toDomainSeq.toSeqDom.sep
  refine (hRo.interior_local X (mem_domains.2 hX) _ _ ⟨funext fun b => ?_, fun b hb => ?_⟩).1.2 (hd X hX P F hF hint hsep hPj hPX)
  · exact hU b.1 b.2
  · exact hJ b.1 hb

/-- **The passage to the configuration**: if a term is defined at a pair which agrees with a configuration and its current on the support, up to the second entry at the bonds which are not interior, then it
is defined at the configuration. -/
theorem _root_.CoreLean.WilsonLoop.FamilyData.mem_domain_of_eqOn {P : Type*} {d : FamilyData N C P} {R₁ : ℕ} [NeZero R₁] {D : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {c : DensityConstants C G} {lam : ℝ}
    (hs : (d.fam D c lam).HasShapeAt G d.X (d.lay D) ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ (d.geom D) (d.bds D) (d.rot D c lam) (((d.regions.biUnion C.relicAnchors) ∩ d.W).image (Site.cast D.size_eq_N0)))
    {R : Config N C.size} {Ub : Config N (SequenceAverages.N0 D.toSeqDom)} {J : Form1 N (SequenceAverages.N0 D.toSeqDom)} (hG : G.LieInput)
    (hU : ∀ b ∈ bondsIn (d.B.support d.X ∩ d.W), R b.1 b.2 = Ub b.1 (b.2.cast D.size_eq_N0))
    (hJ : ∀ b ∈ innerBondsIn (d.B.support d.X ∩ d.W), current (C.spacing 0 : ℂ) hG R b.1 b.2 = J b.1 (b.2.cast D.size_eq_N0)) {fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)} {p : P}
    {r : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {b : Fin d.j → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    (h : (pairRestrict ((d.fam D c lam).support d.X) (Ub, J), r, b) ∈ (d.fam D c lam).domain d.X fl p) :
    (pairRestrict ((d.fam D c lam).support d.X) (R.cast D.size_eq_N0, current (C.spacing 0 : ℂ) hG (R.cast D.size_eq_N0)), r, b) ∈ (d.fam D c lam).domain d.X fl p := by
  have he : (d.fam D c lam).support d.X = (d.B.support d.X ∩ d.W).image (Site.cast D.size_eq_N0) := by
    ext x
    have h1 := (d.B.cut d.W).castGrid_support D.size_eq_N0 (stepGrid D.toSeqDom d.hj) rfl (X := d.X) (X' := d.X)
      (fun x => iff_of_eq (congrArg (· ∈ d.X) (cubeOf_stepGrid D d.hj x))) (x.cast D.size_eq_N0.symm)
    rw [Site.cast_cast_symm] at h1
    refine h1.trans ⟨fun hx => Finset.mem_image.2 ⟨_, hx, Site.cast_cast_symm _ x⟩, fun hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (Site.cast_symm_cast D.size_eq_N0 y).symm ▸ hy
  refine (hs.inner fl p _ _ r b (funext fun c => ?_) fun c hc => ?_).1.1 h
  · have h2 := hU _ (mem_bondsIn_cast D.size_eq_N0 he c)
    rw [Site.cast_cast_symm] at h2
    refine h2.symm.trans ?_
    have h3 := Config.cast_apply_cast D.size_eq_N0 R c.1.1 (c.1.2.cast D.size_eq_N0.symm)
    rw [Site.cast_cast_symm] at h3
    exact h3.symm
  · have h2 := hJ _ (mem_innerBondsIn_cast D.size_eq_N0 he hc)
    rw [Site.cast_cast_symm] at h2
    refine h2.symm.trans ?_
    have h3 := current_cast D.size_eq_N0 (C.spacing 0 : ℂ) hG R c.1.1 (c.1.2.cast D.size_eq_N0.symm)
    rw [Site.cast_cast_symm] at h3
    exact h3.symm

/-- **A boundary term which is defined at all joined pairs of the size `s` is defined at a configuration which it reads** (`prop:chain-membership`(ii), (iii)), at every rotation and boundary field of its
domain. -/
theorem IsReadPair.mem_boundaryTerm {ℓ : Label C n} {s : PairSize} {𝒬 : Finset (ℕ × Finset (Site C.size))} {P : Type*} {d : FamilyData N C P} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 Φ.D₀.toSeqDom))}
    {lam : ℝ} (hW : d.W = ℓ.support) (hWp : d.Wp = ℓ.supportPlus) (hd : d.IsDefinedOver Φ.D₀ Φ.c Φ.Q₀ Φ.ρ Φ.roots Φ.τr 𝔉 ℓ.Ω lam s) {R : Config N C.size}
    (h : Φ.IsReadPair ℓ s 𝒬 d.j (d.B.support d.X) R) {fl : ScaleForms N (SequenceAverages.N0 Φ.D₀.toSeqDom)} (hfl : fl ∈ 𝔉) (hreal : ∀ l μ x, fl l μ x ∈ G.lie) (p : P)
    {r : Site (SequenceAverages.N0 Φ.D₀.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {b : Fin d.j → Form1 N (SequenceAverages.N0 Φ.D₀.toSeqDom)}
    (hr : IsRotation G (d.lay Φ.D₀) ⟨Φ.c.rotationRadius, lam, Φ.c.boundaryFieldRadius⟩ d.j ((d.fam Φ.D₀ Φ.c lam).support d.X) r) (hrad : r ∈ d.rot Φ.D₀ Φ.c lam)
    (hb : IsBoundaryField G ⟨Φ.c.rotationRadius, lam, Φ.c.boundaryFieldRadius⟩ d.j ((d.geom Φ.D₀).boundaryBondsIn (d.bds Φ.D₀) ((d.fam Φ.D₀ Φ.c lam).support d.X)) b) :
    (pairRestrict ((d.fam Φ.D₀ Φ.c lam).support d.X) (R.cast Φ.D₀.size_eq_N0, current (C.spacing 0 : ℂ) Φ.c.hG (R.cast Φ.D₀.size_eq_N0)), r, b) ∈ (d.fam Φ.D₀ Φ.c lam).domain d.X fl p := by
  obtain ⟨Q, hQj, hQΩ, hQX, hQ, hreg, -, hU, hJ⟩ := h
  rw [← hW] at hQX hU hJ
  rw [← hWp] at hreg
  exact FamilyData.mem_domain_of_eqOn hd.1 Φ.c.hG hU hJ (hd.2 fl hfl hreal p Q hQj hQΩ hQX hQ hreg r b hr hrad hb)

/-- **A boundary or relic term of a density is defined at a configuration which it reads**, if the pair leaves the room near the anchors of the regions of the term (`def:other-terms`(iii)): the field of the
move of this pair is zero, so that it satisfies the anchor condition `eq:anchor-move`. -/
theorem IsReadPair.mem_oldTerm (hθ : ∀ m, 0 ≤ Φ.θmv m) {ℓ : Label C n} {P : Type*} {d : FamilyData N C P} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 Φ.D₀.toSeqDom))} {lam : ℝ}
    (hW : d.W = ℓ.support) (hWp : d.Wp = ℓ.supportPlus) (hd : d.IsDefined Φ.D₀ Φ.c Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr 𝔉 ℓ.Ω n lam) {R : Config N C.size}
    (h : Φ.IsReadPair ℓ .strict d.regions d.j (d.B.support d.X) R) {fl : ScaleForms N (SequenceAverages.N0 Φ.D₀.toSeqDom)} (hfl : fl ∈ 𝔉) (hreal : ∀ l μ x, fl l μ x ∈ G.lie) (p : P)
    {r : Site (SequenceAverages.N0 Φ.D₀.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {b : Fin d.j → Form1 N (SequenceAverages.N0 Φ.D₀.toSeqDom)}
    (hr : IsRotation G (d.lay Φ.D₀) ⟨Φ.c.rotationRadius, lam, Φ.c.boundaryFieldRadius⟩ d.j ((d.fam Φ.D₀ Φ.c lam).support d.X) r) (hrad : r ∈ d.rot Φ.D₀ Φ.c lam)
    (hb : IsBoundaryField G ⟨Φ.c.rotationRadius, lam, Φ.c.boundaryFieldRadius⟩ d.j ((d.geom Φ.D₀).boundaryBondsIn (d.bds Φ.D₀) ((d.fam Φ.D₀ Φ.c lam).support d.X)) b) :
    (pairRestrict ((d.fam Φ.D₀ Φ.c lam).support d.X) (R.cast Φ.D₀.size_eq_N0, current (C.spacing 0 : ℂ) Φ.c.hG (R.cast Φ.D₀.size_eq_N0)), r, b) ∈ (d.fam Φ.D₀ Φ.c lam).domain d.X fl p := by
  obtain ⟨⟨j, Ω, X, Ub, J, U⟩, hQj, hQΩ, hQX, hQ, hreg, hroom, hU, hJ⟩ := h
  rw [← hW] at hQX hU hJ
  rw [← hWp] at hreg
  obtain rfl : j = d.j := hQj
  obtain rfl : X = d.supp Φ.D₀ := hQX
  have e : (⟨d.j, Ω, d.supp Φ.D₀, Ub, J, U⟩ : PairData Φ.D₀.toSeqDom N).move Φ.c.hG d.j Ω (d.supp Φ.D₀) 0 0 = ⟨d.j, Ω, d.supp Φ.D₀, Ub, J, U⟩ := PairData.move_zero _ _ _ _
  have ha : ∀ q ∈ d.regions, AnchorMove Φ.D₀.toSeqDom q.1 (d.supp Φ.D₀) (anchorSites Φ.D₀ Φ.Da q) U 0 (Φ.θmv q.1 * 4⁻¹ ^ (n - q.1)) := fun q _ => by
    have h0 : 0 ≤ Φ.θmv q.1 * (4⁻¹ : ℝ) ^ (n - q.1) := mul_nonneg (hθ q.1) (by positivity)
    have h1 : ∀ μ ν z, Transports.gradU (aC Φ.D₀.toSeqDom) U (0 : Form1 N (SequenceAverages.N0 Φ.D₀.toSeqDom)) (μ, ν) z = 0 := fun μ ν z => by
      simp [Transports.gradU, Dfw, Ad]
    refine ⟨fun μ z _ _ => ?_, fun μ ν z _ _ => ?_⟩
    · rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
      exact h0
    · rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero, zero_add, h1 μ ν z, norm_zero, mul_zero]
      exact h0
  have h1 := hd.2 fl hfl hreal p n le_rfl ⟨d.j, Ω, d.supp Φ.D₀, Ub, J, U⟩ Ω hQΩ 0 (by rw [e]; exact hQ) (by rw [e]; exact hroom) ha hreg r b hr hrad hb
  rw [e] at h1
  exact FamilyData.mem_domain_of_eqOn hd.1 Φ.c.hG hU hJ h1

/-! ### All terms of a density -/

/-- The set in which the pair of the third configuration of an operation of the order `n` lies for a term of the scale `j` (`prop:chain-membership`(iii)): `𝔈_j(X; θρ)` if `j < n`, and `𝔈_n(X; ρ)` if
`j = n`. -/
def readSize (n j : ℕ) : PairSize := if j < n then .strict else .large

/-- The relic regions near whose anchors the pair of the third configuration leaves the room of a rotation: those of the term if `j < n`, and none if `j = n`, where the terms are defined on the larger set without a condition on a room (`CoreTerm.IsDefinedLast`). -/
def readRegions (n j : ℕ) (𝒬 : Finset (ℕ × Finset (Site C.size))) : Finset (ℕ × Finset (Site C.size)) := if j < n then 𝒬 else ∅

variable (Φ) in
/-- **The terms of the old action with their sets in `Y₁` read the configuration `R`** (Core, `prop:chain-membership`(iii), `prop:membership-operation`), where the set of a term is its support if it is a
boundary term or a relic term, its set `X^{∼w}` if it is an `𝐑`-term, and its domain if it is a regular term. -/
structure ReadsOldTerms (t : CoreTerm C G n) (hn : n ≤ Φ.D₀.toSeqDom.k) (Y₁ : Finset (Site C.size)) (R : Config N C.size) : Prop where
  boundary : ∀ i ∈ TermAction.bdSet t.label Φ.D₀ hn, (t.familyData Φ.D₀ hn i).B.support (t.familyData Φ.D₀ hn i).X ∩ t.label.support ⊆ Y₁ →
    Φ.IsReadPair t.label (readSize n (t.familyData Φ.D₀ hn i).j) (readRegions n (t.familyData Φ.D₀ hn i).j (t.familyData Φ.D₀ hn i).regions) (t.familyData Φ.D₀ hn i).j ((t.familyData Φ.D₀ hn i).B.support (t.familyData Φ.D₀ hn i).X) R
  rTerm : ∀ i ∈ t.action.rIdx t.label Φ.D₀ hn, (t.action.R i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).sites i.2 ⊆ Y₁ →
    Φ.IsReadPair t.label (readSize n i.1) ∅ i.1 ((t.action.R i.1 ((Nat.lt_succ_iff.1 i.1.2).trans hn)).sites i.2) R
  regular : ∀ j (hj : j ≤ n), 1 ≤ j → ∀ X : Finset (C.pi j (hj.trans hn)).Idx, IsConn X → (C.pi j (hj.trans hn)).unionSites X ⊆ t.label.Λ j → (C.pi j (hj.trans hn)).unionSites X ⊆ Y₁ →
    Φ.IsReadPair t.label (readSize n j) ∅ j ((C.pi j (hj.trans hn)).unionSites X) R

/-- **The boundary and relic terms of a fresh density are defined at a configuration which they read**: those of the scales `j ≤ n` by the clause of a density on the smaller sets, and those of the scale
`n + 1` by the clause of a fresh density on the larger sets, with the margin `1`. The relic regions of a fresh density have scales `m ≤ n`. -/
theorem ReadsOldTerms.mem_boundary {t : CoreTerm C G (n + 1)} {hn : n + 1 ≤ Φ.D₀.toSeqDom.k} {Y₁ : Finset (Site C.size)} {R : Config N C.size} (h : Φ.ReadsOldTerms t hn Y₁ R) (hθ : ∀ m, 0 ≤ Φ.θmv m)
    (hold : t.IsDefinedOnMoves Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr (Φ.fluct t.formation)) (hlast : t.IsDefinedLast Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.τr (Φ.fluct t.formation))
    (hrel : ∀ q ∈ t.label.relics, q.1 ≤ n) {i : FinerIdx (S := Φ.D₀.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}} (hi : i ∈ TermAction.bdSet t.label Φ.D₀ hn)
    (hY : (t.familyData Φ.D₀ hn i).B.support (t.familyData Φ.D₀ hn i).X ∩ t.label.support ⊆ Y₁) :
    ∃ lam : ℝ, (lam = 7 / 8 ∨ lam = 1) ∧ ((t.familyData Φ.D₀ hn i).j = n + 1 → lam = 1) ∧ ∀ fl ∈ Φ.fluct t.formation, (∀ l μ x, fl l μ x ∈ G.lie) → ∀ (p : t.Pending) (r : Site (SequenceAverages.N0 Φ.D₀.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (b : Fin (t.familyData Φ.D₀ hn i).j → Form1 N (SequenceAverages.N0 Φ.D₀.toSeqDom)),
      IsRotation G ((t.familyData Φ.D₀ hn i).lay Φ.D₀) ⟨Φ.c.rotationRadius, lam, Φ.c.boundaryFieldRadius⟩ (t.familyData Φ.D₀ hn i).j (((t.familyData Φ.D₀ hn i).fam Φ.D₀ Φ.c lam).support (t.familyData Φ.D₀ hn i).X) r →
      r ∈ (t.familyData Φ.D₀ hn i).rot Φ.D₀ Φ.c lam →
      IsBoundaryField G ⟨Φ.c.rotationRadius, lam, Φ.c.boundaryFieldRadius⟩ (t.familyData Φ.D₀ hn i).j
        (((t.familyData Φ.D₀ hn i).geom Φ.D₀).boundaryBondsIn ((t.familyData Φ.D₀ hn i).bds Φ.D₀) (((t.familyData Φ.D₀ hn i).fam Φ.D₀ Φ.c lam).support (t.familyData Φ.D₀ hn i).X)) b →
      (pairRestrict (((t.familyData Φ.D₀ hn i).fam Φ.D₀ Φ.c lam).support (t.familyData Φ.D₀ hn i).X) (R.cast Φ.D₀.size_eq_N0, current (C.spacing 0 : ℂ) Φ.c.hG (R.cast Φ.D₀.size_eq_N0)), r, b) ∈
        ((t.familyData Φ.D₀ hn i).fam Φ.D₀ Φ.c lam).domain (t.familyData Φ.D₀ hn i).X fl p := by
  have h1 := h.boundary i hi hY
  by_cases hj : (t.familyData Φ.D₀ hn i).j < n + 1
  · rw [readSize, readRegions, ite_eq_left hj, ite_eq_left hj] at h1
    obtain ⟨lam, hlam, hd⟩ := hold i hi
    exact ⟨lam, hlam, fun h ↦ absurd h hj.ne, fun fl hfl hreal p r b hr hrad hb => h1.mem_oldTerm hθ rfl rfl ((isDefinedAt_iff t Φ.c Φ.D₀ hn Φ.Q₀ Φ.ρ Φ.roots Φ.Da Φ.θmv Φ.τr _ i lam).1 hd) hfl hreal p hr hrad hb⟩
  · rw [readSize, readRegions, ite_eq_right hj, ite_eq_right hj] at h1
    rcases i with i | q
    · obtain ⟨j, X, hX, rfl⟩ := exists_of_mem_bdSet_inl hi
      obtain rfl : j = Fin.last n := Fin.ext (le_antisymm (Nat.lt_succ_iff.1 j.2) (Nat.le_of_succ_le_succ (not_lt.1 hj)))
      exact ⟨1, .inr rfl, fun _ ↦ rfl, fun fl hfl hreal p r b hr hrad hb => h1.mem_boundaryTerm rfl rfl (hlast X hX) hfl hreal p hr hrad hb⟩
    · exact absurd (Nat.lt_succ_of_le (hrel q.1 q.2)) hj

end StepFrame

end CoreLean.WilsonLoop

end
