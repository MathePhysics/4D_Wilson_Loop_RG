module

public import CoreLean.WilsonLoop.Core.StepDensity
public import CoreLean.WilsonLoop.Core.TorusClass
public import CoreLean.WilsonLoop.Core.ReadRegularAlong

@[expose] public section

/-!
# The Classes of the Second Family of a Density

The conditions on the numbers and the sets of a frame under which the classes `Φ.openOver` of the second family have the properties which a step uses.

## Main Statements

* `StepFrame.HasClass`: the conditions.
* `StepFrame.HasClass.openClassData`: **the sets `Φ.collected Rf` give open classes** if the `𝐑`-terms of the smaller scales are families of the construction.
* `StepFrame.HasClass.orbitOver_subset`: the classes contain the pairs of the constructions.
* `StepFrame.HasClass.openOver_conj`: they are closed under the conjugation.
* `StepFrame.HasClass.carriedOn_collected`: the sets are carried by the symmetries of the grid.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The domains of a family on another lattice are closed under the conjugation, if those of the family are. -/
theorem RTermFamily.conj_mem_castGrid {n n' : ℕ} [NeZero n] [NeZero n'] {π : CubeGrid n} {R : RTermFamily N π} (h : ∀ X, ∀ q ∈ R.domain X, q.conj ∈ R.domain X)
    (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) : ∀ X, ∀ q ∈ (R.castGrid e π' hs).domain X, q.conj ∈ (R.castGrid e π' hs).domain X := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  exact h

/-- The pairs of the class of a scale. -/
theorem OpenClassData.mem_termClass_over {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)}
    {𝒟 : ℕ → RealPairSets S N} {n : ℕ} {α₀ α₁ : ℝ} (h : OpenClassData Q ρ r₀ r₁ c 𝓡 𝓡₀ 𝒟 n α₀ α₁) {j : ℕ} (hj : j ≤ n) {X : Set (Tor (ellT S.L S.mT))}
    {p : RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (RetainedSmallField.fineSet S X) N} :
    p ∈ (h.termClass j hj).over X ↔ p ∈ pairClass Q (min α₀ α₁) 𝒟 j X ∧ ∃ A', PairSpaceRep Q j X α₀ α₁ α₀ p.1 p.2 A' := Iff.rfl

/-- The class of a scale reads the sets of this and the smaller scales only. -/
theorem pairClass_congr {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {h : ℝ} {𝒟 𝒟' : ℕ → RealPairSets S N} {n : ℕ} (h𝒟 : ∀ m ≤ n, 𝒟 m = 𝒟' m) :
    ∀ m ≤ n, pairClass Q h 𝒟 m = pairClass Q h 𝒟' m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    funext X
    refine Set.ext fun p => ?_
    rw [mem_pairClass, mem_pairClass, h𝒟 m hm]
    refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
    rw [ih j hj (hj.le.trans hm)]

namespace StepFrame

/-- **The conditions on the classes of the second family**: the numbers of the derived pairs, the depths of the collection, the roots, and the closure of the spaces under the gauge
transformations and the conjugation. -/
structure HasClass (Φ : StepFrame C G) : Prop where
  complex : G.carrier ≤ G.complexified
  le_L : 28 ≤ C.L
  valid : Φ.ρ.IsValid N C.L
  numbers : ∀ j ≤ C.k, IsDerivedNumbers Φ.D₀.toSeqDom N Φ.ρ Φ.r₀ Φ.r₁ Φ.cD j Φ.c.ᾱ₀ Φ.c.ᾱ₁
  repGauge : ∀ j ≤ C.k, RepGauge Φ.Q₀ j Φ.c.ᾱ₀ Φ.c.ᾱ₁
  trivial : ∀ j ≤ C.k, ∀ X, IsMoveBase Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots j X (trivialData Φ.c.hG j X)
  /-- The trivial pair is a pair of the constructions, and of the spaces of the regular terms. -/
  trivial_over : ∀ j ≤ C.k, ∀ X, (restrictPair Φ.D₀.toSeqDom X (fun _ _ => 1) (current (aC Φ.D₀.toSeqDom) Φ.c.hG (fun _ _ => 1)),
    restrictSupport Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom X) (fun _ _ => 1)) ∈ orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots j Φ.c.ᾱ₀ Φ.c.ᾱ₁ X
  trivial_rep : ∀ j ≤ C.k, ∀ X, restrictPair Φ.D₀.toSeqDom X (fun _ _ => 1) (current (aC Φ.D₀.toSeqDom) Φ.c.hG (fun _ _ => 1)) ∈ pairSpace₂ Φ.Q₀ j X Φ.c.ᾱ₀ Φ.c.ᾱ₁
  rootClass : ∃ 𝓒, IsRootClass Φ.Q₀ Φ.ρ Φ.roots 𝓒
  /-- The depths of the collection (`eq:collection-depth`). -/
  two_le_depth : ∀ j, 1 ≤ j → j + Φ.c.collection.depth C j ≤ C.k → 2 ≤ Φ.c.collection.depth C j
  deep : ∀ j, 1 ≤ j → j + Φ.c.collection.depth C j ≤ C.k → IsDeepRadii Φ.D₀.toSeqDom Φ.ρ Φ.r₀ Φ.r₁ Φ.cD (Φ.c.collection.depth C j) j
  r_dvd : ∀ j (hj : j ≤ C.k) (hd : j + Φ.c.collection.depth C j ≤ C.k), 1 ≤ j → (C.r j hj).side ∣ (C.pi (j + Φ.c.collection.depth C j) hd).side
  /-- The numbers of a pair within the larger numbers are those of a root of the third kind. -/
  third₀ : ∀ i ≤ C.k, 4 * Φ.ρ.ρ₀ i ≤ Φ.r₀
  third₁ : ∀ i ≤ C.k, 4 * Φ.ρ.ρ₁ i ≤ Φ.r₁
  /-- The spaces are closed under the conjugation. -/
  rep_conj : ∀ j ≤ C.k, ∀ X q U A', PairSpaceRep Φ.Q₀ j X Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀ q U A' → ∃ A'', PairSpaceRep Φ.Q₀ j X Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀ (conjPair q) U A''
  /-- The spaces of the regular terms are those of the reference sequence. -/
  regular_mem : ∀ j hj X, ∀ q ∈ Φ.Sp.regularPairs Φ.c j hj X,
    pairOnEquiv (Φ.D₀.ef_preimage_toTorus ((C.pi j hj).unionSites X)) q ∈ pairSpace₂ Φ.Q₀ j (C.toTorus ((C.pi j hj).unionSites X)) Φ.c.ᾱ₀ Φ.c.ᾱ₁
  regular_of_mem : ∀ j hj X, ∀ q : PairOn N ((C.pi j hj).unionSites X),
    pairOnEquiv (Φ.D₀.ef_preimage_toTorus ((C.pi j hj).unionSites X)) q ∈ pairSpace₂ Φ.Q₀ j (C.toTorus ((C.pi j hj).unionSites X)) Φ.c.ᾱ₀ Φ.c.ᾱ₁ → q ∈ Φ.Sp.regularPairs Φ.c j hj X
  regular_conj : ∀ j hj X, ∀ q ∈ Φ.Sp.regularPairs Φ.c j hj X, q.conj ∈ Φ.Sp.regularPairs Φ.c j hj X
  derivedOver_eq : ∀ j hj, Φ.Sp.derivedOver j hj = torusOver Φ.D₀ hj (orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots j Φ.c.ᾱ₀ Φ.c.ᾱ₁)
  /-- The rate and the sum of the collected terms (`lem:collection-depth`). -/
  rate : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * Φ.c.κ
  ϱ_nonneg : ∀ j, 0 ≤ Φ.c.ϱ j
  collected_le : ∀ n, n + 1 ≤ C.k →
    (∑ j : Fin n, if (j + 1 : ℕ) + Φ.c.collection.depth C (j + 1) = n + 1 then collectedConst C Φ.c.κ (Φ.c.collection.depth C) Φ.c.ϱ (j + 1) else 0) ≤ Φ.c.Ec (n + 1) / 2

namespace HasClass

variable {Φ : StepFrame C G} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {n : ℕ}

/-- The scales whose terms are collected at the scale `m` are smaller than `m`. -/
theorem lt_of_collected (h : Φ.HasClass) {m i : ℕ} (hm : m ≤ C.k) (hi : 1 ≤ i ∧ i + Φ.c.collection.depth C i = m) : i < m := by
  have := h.two_le_depth i hi.1 (hi.2.trans_le hm)
  omega

/-- **The classes up to the scale `n + 1` read the `𝐑`-terms up to the scale `n`.** -/
theorem openOver_congr (h : Φ.HasClass) {Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} (hn : n + 1 ≤ C.k) (hRf : ∀ j hj, j ≤ n → Rf' j hj = Rf j hj) {m : ℕ} (hm : m ≤ n + 1) :
    Φ.openOver Rf' m = Φ.openOver Rf m := by
  have h1 : ∀ m' ≤ n + 1, Φ.collected Rf' m' = Φ.collected Rf m' := fun m' hm' => by
    have h2 : ∀ i (hi : i ≤ Φ.D₀.toSeqDom.k), 1 ≤ i ∧ i + Φ.c.collection.depth C i = m' → Φ.rCast Rf' i hi = Φ.rCast Rf i hi := fun i hi hI => by
      unfold rCast
      rw [hRf i hi (Nat.lt_succ_iff.1 ((h.lt_of_collected (hm'.trans hn) hI).trans_le hm'))]
    funext X
    refine Set.ext fun p => forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hI => ?_
    rw [h2 i hi hI]
  have h3 := pairClass_congr (Q := Φ.Q₀) (h := min Φ.c.ᾱ₀ Φ.c.ᾱ₁) h1 m hm
  funext X
  unfold openOver
  rw [h3]

/-- **The sets `Φ.collected Rf` give open classes** up to the scale `n`, if the `𝐑`-terms of the scales below `n` are families of the construction. -/
theorem openClassData (h : Φ.HasClass) (hn : n ≤ C.k) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n → Φ.IsRFamily hj (Rf j hj)) :
    OpenClassData Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots (Φ.collected Rf) n Φ.c.ᾱ₀ Φ.c.ᾱ₁ where
  complex := h.complex
  numbers := fun j hj => h.numbers j (hj.trans hn)
  repGauge := fun j hj => h.repGauge j (hj.trans hn)
  trivial := fun j hj => h.trivial j (hj.trans hn)
  isOpen := fun m hm => isPairClass_collectedPairs Φ.c.hG fun i hi hI => by
    have hR := hRf i hi hI.1 ((h.lt_of_collected (hm.trans hn) hI).trans_le hm)
    obtain ⟨_, _, hb⟩ := hR.bounded.castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hi) rfl
    exact isPairClass_orbitPairs Φ.c.hG hb (hR.openDomains.castGrid _ _ _)
  joined := fun m hm X p hp i hi hI => by
    have hR := hRf i hi hI.1 ((h.lt_of_collected (hm.trans hn) hI).trans_le hm)
    obtain ⟨_, _, hb⟩ := hR.bounded.castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hi) rfl
    obtain ⟨𝓒, h𝓒⟩ := h.rootClass
    exact deep_mem_orbitPairs h.complex h.le_L h.valid hb (h.deep i hI.1 (hI.2.trans_le (hm.trans hn))) h𝓒 (areDeepRoots_stepRoots _ _ _) hI.2.le hR.defined hp

/-- The class `Φ.openOver` is the class of pairs of the open classes. -/
theorem mem_termClass_over (h : Φ.HasClass) (hn : n ≤ C.k) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n → Φ.IsRFamily hj (Rf j hj)) {m : ℕ} (hm : m ≤ n)
    {X : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
    {p : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom X × SupportedConfig Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom X) N} :
    p ∈ ((h.openClassData hn hRf).termClass m hm).over X ↔ p ∈ Φ.openOver Rf m X :=
  (h.openClassData hn hRf).mem_termClass_over hm

/-- **The classes contain the pairs of the constructions.** -/
theorem orbitOver_subset (h : Φ.HasClass) {m : ℕ} (hm : m ≤ C.k) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < m → Φ.IsRFamily hj (Rf j hj)) (X : Set (Tor (ellT C.L C.mT))) :
    orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots m Φ.c.ᾱ₀ Φ.c.ᾱ₁ X ⊆ Φ.openOver Rf m X :=
  (h.openClassData hm hRf).orbitOver_subset le_rfl X

/-- The pairs of the constructions on the lattice of the density lie in the classes. -/
theorem derivedOver_subset (h : Φ.HasClass) {m : ℕ} (hm : m ≤ C.k) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < m → Φ.IsRFamily hj (Rf j hj)) (F : Finset (C.pi m hm).Idx) :
    Φ.Sp.derivedOver m hm F ⊆ torusOver Φ.D₀ hm (Φ.openOver Rf m) F := by
  rw [h.derivedOver_eq]
  exact fun _ hp => h.orbitOver_subset hm hRf _ hp

/-- The sets `Φ.collected Rf` are closed under the conjugation. -/
theorem collected_conj (h : Φ.HasClass) {m : ℕ} (hm : m ≤ C.k) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < m → Φ.IsRFamily hj (Rf j hj)) : ConjClosed G (Φ.collected Rf m) :=
  conjClosed_collectedPairs fun i hi hI => conjClosed_orbitPairs fun Y _ =>
    RTermFamily.conj_mem_castGrid (hRf i hi hI.1 (h.lt_of_collected hm hI)).conj_mem Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hi) rfl Y

/-- **The classes are closed under the conjugation.** -/
theorem openOver_conj (h : Φ.HasClass) {m : ℕ} (hm : m ≤ C.k) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < m → Φ.IsRFamily hj (Rf j hj))
    {X : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
    {q : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom X} {U : SupportedConfig Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom X) N} (hq : (q, U) ∈ Φ.openOver Rf m X) :
    (conjPair q, U) ∈ Φ.openOver Rf m X := by
  obtain ⟨h1, A', h2⟩ := hq
  have h3 : ∀ m' ≤ m, ConjClosed G (Φ.collected Rf m') := fun m' hm' => h.collected_conj (hm'.trans hm) fun j hj h1 h2 => hRf j hj h1 (h2.trans_le hm')
  have h4 : ConjClosed G (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) m) := conjClosed_pairClass h3 m le_rfl
  exact ⟨h4 X q U h2.real_mem h1, h.rep_conj m hm X q U A' h2⟩

/-- **The classes are invariant under the gauge transformations.** -/
theorem openOver_gauge (h : Φ.HasClass) {m : ℕ} (hm : m ≤ C.k) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j < m → Φ.IsRFamily hj (Rf j hj))
    {X : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
    {q : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom X} {U : SupportedConfig Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom X) N} (hq : (q, U) ∈ Φ.openOver Rf m X)
    {w : Site (SequenceAverages.N0 Φ.D₀.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) :
    (gaugePair Φ.D₀.toSeqDom w q, supportGauge U w) ∈ Φ.openOver Rf m X := by
  obtain ⟨h1, A', h2⟩ := hq
  exact ⟨((h.openClassData hm hRf).isPairClass m le_rfl).gauge X q U h1 w hw, h.repGauge m hm X q U A' h2 w hw⟩

/-- **The sets `Φ.collected Rf` are carried by the symmetries of the grid of a larger scale** which preserve a grid of the side of `𝗋_n`. -/
theorem carriedOn_collected (h : Φ.HasClass) {n' : ℕ} (hn : n' + 1 ≤ C.k) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n' → Φ.IsRFamily hj (Rf j hj))
    {ρ' : CubeGrid (SequenceAverages.N0 Φ.D₀.toSeqDom)} (hρ : ρ'.side = (C.r (n' + 1) hn).side) {W : Finset (scaleGrid Φ.D₀.toSeqDom (n' + 1)).Idx}
    {l : LatticeSymm (stepGrid Φ.D₀.toSeqDom hn).num} (hl : l ∈ (stepGrid Φ.D₀.toSeqDom hn).gridSymms ρ')
    (hc : l.shift = 0 ∨ FitsHalfTorus ((stepGrid Φ.D₀.toSeqDom hn).unionSites W)) {m : ℕ} (hm : m ≤ n') :
    CarriedOn (gridLatSym hn l) (gset Φ.D₀.toSeqDom (n' + 1) W) m (Φ.collected Rf m) :=
  carriedOn_collectedPairs fun i hi hI => by
    have hin : i ≤ n' := ((h.lt_of_collected (hm.trans ((Nat.le_succ n').trans hn)) hI).trans_le hm).le
    obtain ⟨_, _, hb⟩ := (hRf i hi hI.1 hin).bounded.castGrid Φ.D₀.size_eq_N0 (stepGrid Φ.D₀.toSeqDom hi) rfl
    exact carriedOn_orbitPairs hb hn (hin.trans (Nat.le_succ n')) (by rw [Φ.rGrid_side, hρ]; exact CubeSystem.r_side_dvd_r_of_le (hin.trans (Nat.le_succ n')) hn) hl hc m

end HasClass

end StepFrame

end CoreLean.WilsonLoop

end
