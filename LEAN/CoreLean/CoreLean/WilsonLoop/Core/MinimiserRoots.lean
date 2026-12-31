module

public import CoreLean.WilsonLoop.Core.LayerCurrents
public import CoreLean.WilsonLoop.Core.StepArgJoined
public import CoreLean.WilsonLoop.Core.JoinedStepFamily
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

@[expose] public section

/-!
# The roots of the pairs of the constructions: the critical configurations, and the configurations over them

Core, `def:evaluation-pairs`(i) and `lem:gauge-margin`, the part "The root" and the statement without the margin. The pairs of the constructions of a step are formed over the
trivial pair and over the critical gauge fields, with their own currents: the backgrounds of the density and the minimal configurations for small real data. A critical gauge field is
given with its sequence of domains, a support which contains the domain of the root, and plaquettes in the layers of at most `α_l(a₀/a_l)²`. The bounds on its current are proved
(`exists_layer_current`), and with them the two properties of the roots which a step uses.

The configurations of the chains, `def:evaluation-pairs`(ii), are roots as well. Such a root is a configuration `W` with values in `GL_N(ℂ)` with its own current, over a critical gauge field,
which is its gauge field and its real point. No bound on `W` belongs to the class: the pairs over which one forms satisfy the explicit conditions at every stage (`Formed.InSet`), and the properties
of the roots which a step uses concern the critical gauge field.

* `selfRoot`: a gauge field with its own current as a root; `IsLayerRegular`: the bounds in the layers.
* `criticalRoots`: the trivial pair and the critical gauge fields, with their own currents.
* `stepRoots`: the class of the roots, the configurations over these, with `trivialRoot_mem_stepRoots`, `restrict_mem_stepRoots`, and `areDeepRoots_stepRoots`; `exists_layerRoots_regular`, `isLayerRegular_of_mem_stepRoots`: the bounds hold for it.
* `isRootClass_stepRoots`: what the formations use of the roots.
* `hasRegularRoots_of_layerRegular`: the margins of the roots.
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete RetainedGauge RetainedVariational RetainedSmallField LatticePaths BlockHolonomies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

/-- **A gauge field with its own current as a root**, at the scale `m`, with the sequence `Ω`, on the domain `X`; it is its own base and its own real point. -/
def selfRoot (hG : G.LieInput) (S : SeqDom) (m : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (X : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) : Root S N :=
  ⟨⟨m, Ω, X, U, current (aC S) hG U, U⟩, U, ⟨m, Ω, X, U, current (aC S) hG U, U⟩, U⟩

/-- **The conditions on the bases of the roots** (`def:evaluation-pairs`(i), (ii)): `support R' Ω' W` says that `W` is a support of the kind asked for in (i) for the sequence `Ω'` with the separation `R'`, and `holds j Ω X U W` that `W` is a base over the gauge field `U` for the label
`(j, Ω, X)`; a base for a label is one for the labels below it; `reg` are the numbers of the regularity of a gauge field which is a base over itself. The torus is `T`, a set of sites of the fine lattice is a `Set F`, and a configuration is an element of `C`, so that the conditions do not depend on the domains of the reference sequence. -/
structure RootBases (T F C : Type) where
  Kreg : ℝ
  reg : ℕ → ℝ
  support : ℕ → (ℕ → Set T) → Set F → Prop
  holds : ℕ → (ℕ → Set T) → Set T → C → C → Prop
  mono : ∀ {j j' : ℕ} {Ω Ω' : ℕ → Set T} {X X' : Set T} {U W : C}, holds j Ω X U W → j' ≤ j → (∀ l ≤ j', Ω' l ⊆ Ω l) → X' ⊆ X → holds j' Ω' X' U W

/-- **The critical gauge fields as roots** (`def:evaluation-pairs`(i)): the gauge field `1`; the gauge fields which are bases over themselves, that is, on the domain of the root a transform of the minimal configuration of a sequence of domains of any block size (as the first chain over the gauge
field of an old term), and which are regular in the layers with the numbers `𝔅.reg` and the constant `𝔅.Kreg` for the currents; and the gauge fields which are critical for a sequence of domains on a support containing the domain of the root, with plaquettes
of at most `α_l(a₀/a_l)²` in the domains `Ω'_l` of this sequence, where the support is one of the kind `𝔅.support`; each with its own current, at a scale `m`, for a nested sequence `Ω_l ⊂ Ω'_l`, `l ≤ m`. -/
def criticalRoots (hG : G.LieInput) (S : SeqDom) (α : ℕ → ℝ)
    (𝔅 : RootBases (Tor (ellT S.L S.mT)) (Site (SequenceAverages.N0 S)) (Config N (SequenceAverages.N0 S))) : Set (Root S N) :=
  {r | ∃ (m : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (X : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)),
    r = selfRoot hG S m Ω X U ∧ Ω 0 = univ ∧ (∀ i < m, Ω (i + 1) ⊆ Ω i) ∧ ((m ≤ S.k ∧ U = 1) ∨ (m ≤ S.k ∧ 𝔅.holds m Ω X U U ∧ IsLayerRegular hG S 𝔅.Kreg 𝔅.reg (selfRoot hG S m Ω X U).P) ∨
      ∃ R' hR' Ω' h0 h1 h2 h3 h4, 4 * S.L ≤ R' * S.L ^ S.mM ∧ (∀ l ≤ m, Ω l ⊆ Ω' l) ∧
        ∃ W : Set (Site (SequenceAverages.N0 S)), 𝔅.support R' Ω' W ∧ IsLayerCritical hG (setDomains S R' hR' Ω' h0 h1 h2 h3 h4) α m W U ∧ ∀ x, S.ef x ∈ X → x ∈ W)}

/-- **The roots of the pairs of the constructions** (`def:evaluation-pairs`(i), (ii)): the configurations `W` with their own currents at the interior bonds of the domain, over a critical gauge
field, which is the gauge field and the real point of the root, with the same label. For `W` equal to the gauge field these are the roots of the kind (i); the configurations of a chain are over
the configuration of the chain at the real point. A configuration other than the gauge field is a base over it (`𝔅.holds`). With a root the class contains its restrictions (`restrict_mem_stepRoots`). -/
def stepRoots (hG : G.LieInput) (S : SeqDom) (α : ℕ → ℝ)
    (𝔅 : RootBases (Tor (ellT S.L S.mT)) (Site (SequenceAverages.N0 S)) (Config N (SequenceAverages.N0 S))) : Set (Root S N) :=
  {r | r.real ∈ criticalRoots hG S α 𝔅 ∧ r.R = ⟨r.P.j, r.P.Ω, r.P.X, r.R.Ub, r.R.J, r.P.U⟩ ∧ r.P.Ub = r.W ∧
    (∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S r.P.X) μ x → r.P.J μ x = CoreLean.current (aC S) hG r.W μ x) ∧ (r.W = r.P.U ∨ 𝔅.holds r.P.j r.P.Ω r.P.X r.P.U r.W)}

variable (𝔅 : RootBases (Tor (ellT S.L S.mT)) (Site (SequenceAverages.N0 S)) (Config N (SequenceAverages.N0 S)))

/-- **The critical gauge fields of the first and the third kind**: the gauge field `1` and the gauge fields which are critical on a support, with small plaquettes in the layers. Their regularity has the numbers `Cα_l` (`exists_layerRoots_regular`); the backgrounds and the minimal configurations for small data are of this kind. -/
def layerRoots (hG : G.LieInput) (S : SeqDom) (α : ℕ → ℝ)
    (𝔅 : RootBases (Tor (ellT S.L S.mT)) (Site (SequenceAverages.N0 S)) (Config N (SequenceAverages.N0 S))) : Set (Root S N) :=
  {r | ∃ (m : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (X : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)),
    r = selfRoot hG S m Ω X U ∧ Ω 0 = univ ∧ (∀ i < m, Ω (i + 1) ⊆ Ω i) ∧ ((m ≤ S.k ∧ U = 1) ∨
      ∃ R' hR' Ω' h0 h1 h2 h3 h4, 4 * S.L ≤ R' * S.L ^ S.mM ∧ (∀ l ≤ m, Ω l ⊆ Ω' l) ∧
        ∃ W : Set (Site (SequenceAverages.N0 S)), 𝔅.support R' Ω' W ∧ IsLayerCritical hG (setDomains S R' hR' Ω' h0 h1 h2 h3 h4) α m W U ∧ ∀ x, S.ef x ∈ X → x ∈ W)}

omit [NeZero N] in
/-- The critical gauge fields of the first and the third kind are critical gauge fields. -/
theorem layerRoots_subset_criticalRoots {α : ℕ → ℝ} : layerRoots hG S α 𝔅 ⊆ criticalRoots hG S α 𝔅 := by
  rintro r ⟨m, Ω, X, U, e, h0, ha, h | h⟩
  · exact ⟨m, Ω, X, U, e, h0, ha, .inl h⟩
  · exact ⟨m, Ω, X, U, e, h0, ha, .inr (.inr h)⟩

omit [NeZero N] in
/-- The critical gauge fields are roots. -/
theorem criticalRoots_subset_stepRoots {α : ℕ → ℝ} : criticalRoots hG S α 𝔅 ⊆ stepRoots hG S α 𝔅 := by
  intro r hr
  have hr' := hr
  obtain ⟨m, Ω, X, U, rfl, -⟩ := hr
  exact ⟨hr', rfl, rfl, fun _ _ _ => rfl, Or.inl rfl⟩

omit [NeZero N] in
/-- **The critical gauge field of a root**, with the label of the root. -/
theorem exists_of_mem_stepRoots {α : ℕ → ℝ} {r : Root S N} (hr : r ∈ stepRoots hG S α 𝔅) :
    selfRoot hG S r.P.j r.P.Ω r.P.X r.P.U ∈ criticalRoots hG S α 𝔅 ∧ r.R = (selfRoot hG S r.P.j r.P.Ω r.P.X r.P.U).P ∧ r.WR = r.P.U := by
  obtain ⟨h, e, -, -, -⟩ := hr
  have h' := h
  obtain ⟨m, Ω, X, U, he, -⟩ := h
  have e1 : r.R = ⟨m, Ω, X, U, current (aC S) hG U, U⟩ := congrArg Root.P he
  have e2 : r.WR = U := congrArg Root.W he
  have e3 := e.symm.trans e1
  injection e3 with a1 a2 a3 a4 a5 a6
  have e4 : r.R = (selfRoot hG S r.P.j r.P.Ω r.P.X r.P.U).P := by rw [e1, a1, a2, a3, a6]; rfl
  refine ⟨?_, e4, e2.trans a6.symm⟩
  rw [he, ← a1, ← a2, ← a3, ← a6] at h'
  exact h'

omit [NeZero N] in
/-- The trivial pair on the torus is a root. -/
theorem trivialRoot_mem_stepRoots (hG : G.LieInput) {α : ℕ → ℝ} {k' : ℕ} (hk : k' ≤ S.k) : trivialRoot S N k' ∈ stepRoots hG S α 𝔅 := by
  refine criticalRoots_subset_stepRoots 𝔅 ⟨k', fun _ => univ, univ, 1, ?_, rfl, fun _ _ => subset_rfl, Or.inl ⟨hk, rfl⟩⟩
  unfold selfRoot trivialRoot
  rw [current_one]

omit [NeZero N] in
/-- The bounds at a scale contain those at the lower scales. -/
theorem IsLayerCritical.mono {T : SeqDom} {α : ℕ → ℝ} {m j : ℕ} (hj : j ≤ m) {W : Set (Site (SequenceAverages.N0 T))} {U : Config N (SequenceAverages.N0 T)}
    (h : IsLayerCritical hG T α m W U) : IsLayerCritical hG T α j W U :=
  ⟨hj.trans h.le, h.collar, h.real, fun l hl => h.plaq l (hl.trans hj), h.crit⟩

omit [NeZero N] in
/-- **The class of the roots contains the restrictions of its elements** to the labels below them. -/
theorem restrict_mem_stepRoots {α : ℕ → ℝ} {r : Root S N} (hr : r ∈ stepRoots hG S α 𝔅) {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
    (hb : IsBelow r.P j Ω X) : (⟨r.P.restrict j Ω X, r.W, r.R.restrict j Ω X, r.WR⟩ : Root S N) ∈ stepRoots hG S α 𝔅 := by
  obtain ⟨hc, e, e'⟩ := exists_of_mem_stepRoots 𝔅 hr
  obtain ⟨-, -, hW, hJ, hB⟩ := hr
  refine ⟨?_, by rw [e]; rfl, hW, fun μ x hI => hJ μ x (WalkFamilies.isInteriorBond_mono (fun _ hy => hb.set hy) hI),
    hB.imp_right fun h => 𝔅.mono h hb.scale hb.seq hb.set⟩
  show (⟨r.R.restrict j Ω X, r.WR, r.R.restrict j Ω X, r.WR⟩ : Root S N) ∈ criticalRoots hG S α 𝔅
  rw [e, e']
  obtain ⟨m, Ω₁, X₁, U, he, -, -, h⟩ := hc
  have e1 := congrArg Root.P he
  injection e1 with a1 a2 a3 a4 a5 a6
  rw [← a1, ← a2, ← a3, ← a6] at h
  refine ⟨j, Ω, X, r.P.U, rfl, hb.zero, hb.anti, ?_⟩
  rcases h with ⟨hk, h1⟩ | ⟨hk, h1, h2⟩ | ⟨R', hR', Ω', h0, h1, h2, h3, h4, hRM, hΩ, W, hS, h, hXW⟩
  · exact Or.inl ⟨hb.scale.trans hk, h1⟩
  · exact Or.inr (Or.inl ⟨hb.scale.trans hk, 𝔅.mono h1 hb.scale hb.seq hb.set, h2.restrict ⟨hb.scale, hb.zero, hb.anti, hb.seq, hb.set⟩⟩)
  · exact Or.inr (Or.inr ⟨R', hR', Ω', h0, h1, h2, h3, h4, hRM, fun l hl => (hb.seq l hl).trans (hΩ l (hl.trans hb.scale)), W, hS, h.mono hb.scale, fun x hx => hXW x (hb.set hx)⟩)

omit [NeZero N] in
/-- **The step on the minimisers for the collected terms**: the class is its own class of deep roots. -/
theorem areDeepRoots_stepRoots {α : ℕ → ℝ} (D j₀ : ℕ) : AreDeepRoots (stepRoots (N := N) hG S α 𝔅) (stepRoots hG S α 𝔅) D j₀ :=
  fun _ hr _ _ _ hb _ _ _ hX _ hj => restrict_mem_stepRoots 𝔅 hr
    ⟨(by omega : _ ≤ _ + D).trans hj |>.trans hb.scale, hb.zero, fun i hi => hb.anti i (by omega), fun i hi => hb.seq i (by omega), hX.trans hb.set⟩

/-- **A plaquette of the support which starts in `Ω_l`** is bounded in the unit of `Ω_l`: if it is not contained in `Ω_l`, it is contained in `Ω_{l-1}`. -/
theorem IsLayerCritical.plaq_start {T : SeqDom} (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM) {α : ℕ → ℝ} (hα : Monotone α) (hα0 : 0 ≤ α 0) {m : ℕ} {W : Set (Site (SequenceAverages.N0 T))}
    {U : Config N (SequenceAverages.N0 T)} (h : IsLayerCritical hG T α m W U) {l : ℕ} (hl : l ≤ m) {μ ν : Fin 4} {x : Site (SequenceAverages.N0 T)} (hx : T.ef x ∈ T.Ω l)
    (hP : PlaqIn W μ ν x) : hs ((CoreLean.plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ (T.L : ℝ) ^ 2 * α l * (SequenceAverages.a0 T / sp T.L T.k l) ^ 2 := by
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hαn : ∀ i, 0 ≤ α i := fun i => hα0.trans (hα (Nat.zero_le i))
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have hu : ∀ y, y ∈ T.toDomSeq.Ω 0 := fun y => by rw [T.toDomSeq.Ω_zero]; exact mem_univ y
    exact (h.plaq 0 hl μ ν x ⟨⟨hP.1, hu _⟩, ⟨hP.2.1, hu _⟩, ⟨hP.2.2.1, hu _⟩, ⟨hP.2.2.2, hu _⟩⟩).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hαn 0) (one_le_pow₀ hL1)) (sq_nonneg _))
  obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
  -- the corners lie in `Ω_i`
  have hmem : ∀ y, Blocks.dinf y x ≤ 2 → y ∈ T.toDomSeq.Ω i := fun y hy => by
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [T.toDomSeq.Ω_zero]; exact mem_univ y
    · refine T.mem_toDomSeq_Ω.2 (ef_mem_of_dinf_le hRM hi1 (by have := h.le; omega) (x := x) hx (hy.trans ?_))
      exact (by have := T.three_le_L; omega : 2 ≤ T.L).trans ((Nat.le_self_pow (Nat.succ_ne_zero i) _).trans (Nat.le_mul_of_pos_left _ two_pos))
  have h1 := h.plaq i ((Nat.le_succ i).trans hl) μ ν x ⟨⟨hP.1, hmem _ (by rw [Blocks.dinf_self]; omega)⟩, ⟨hP.2.1, hmem _ ((CoreLean.dinf_add_unit x μ).trans one_le_two)⟩,
    ⟨hP.2.2.1, hmem _ ((CoreLean.dinf_add_unit x ν).trans one_le_two)⟩,
    ⟨hP.2.2.2, hmem _ ((Blocks.dinf_triangle _ (x + unit _ μ) _).trans (Nat.add_le_add (CoreLean.dinf_add_unit _ ν) (CoreLean.dinf_add_unit x μ)))⟩⟩
  have hs0 := (Lattices.sp_pos (k := T.k) T.Lpos i).ne'
  have hL0 : (T.L : ℝ) ≠ 0 := by exact_mod_cast T.Lpos.ne'
  have e : (T.L : ℝ) ^ 2 * α (i + 1) * (SequenceAverages.a0 T / sp T.L T.k (i + 1)) ^ 2 = α (i + 1) * (SequenceAverages.a0 T / sp T.L T.k i) ^ 2 := by
    rw [sp_succ]
    field_simp
  rw [e]
  exact h1.trans (mul_le_mul_of_nonneg_right (hα (Nat.le_succ i)) (sq_nonneg _))

/-- **The critical gauge fields of the first and the third kind are regular in the layers**, with the constants `Cα_l`, if `α` is nondecreasing and `α_k ≤ c`. -/
theorem exists_layerRoots_regular (hG : G.LieInput) (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ LayerCurrentHold (N := N) hG L c C ∧ ∀ (S : SeqDom), S.L = L → ∀ {α : ℕ → ℝ}, Monotone α → 0 ≤ α 0 → α S.k ≤ c → ∀ 𝔅 : RootBases (Tor (ellT S.L S.mT)) (Site (SequenceAverages.N0 S)) (Config N (SequenceAverages.N0 S)), ∀ r ∈ layerRoots (N := N) hG S α 𝔅,
      IsLayerRegular hG S 1 (fun l => C * α l) r.P := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_layer_current (N := N) hG hGc L hL
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  refine ⟨c, C + (L : ℝ) ^ 2, hc, hL2.trans (le_add_of_nonneg_left hC), LayerCurrentHold.mono (C := C) H (le_add_of_nonneg_right (sq_nonneg _)), fun S hSL α hα hα0 hαc 𝔅 r hr => ?_⟩
  have hαn : ∀ i, 0 ≤ α i := fun i => hα0.trans (hα (Nat.zero_le i))
  have hsq : ∀ l, 0 ≤ (SequenceAverages.a0 S / sp S.L S.k l) ^ 2 := fun l => sq_nonneg _
  have hs3 : ∀ l, 0 ≤ sp S.L S.k l ^ 3 := fun l => (pow_pos (Lattices.sp_pos S.Lpos l) 3).le
  obtain ⟨m, Ω, X, U, rfl, -, -, hr⟩ := hr
  rcases hr with ⟨-, rfl⟩ | ⟨R', hR', Ω', h0, h1, h2, h3, h4, hRM, hΩ, W, -, h, hXW⟩
  · exact isLayerRegular_one le_rfl (fun l => mul_nonneg (by linarith only [hC, hL2]) (hαn l)) rfl
  · have hC1 : ∀ l, α l ≤ (C + (L : ℝ) ^ 2) * α l := fun l => le_mul_of_one_le_left (hαn l) (hL2.trans (le_add_of_nonneg_left hC))
    have hC2 : ∀ l, C * α l ≤ (C + (L : ℝ) ^ 2) * α l := fun l => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (hαn l)
    have hC3 : ∀ l, (L : ℝ) ^ 2 * α l ≤ (C + (L : ℝ) ^ 2) * α l := fun l => mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (hαn l)
    have hmk : m ≤ S.k := h.le
    have hmem : ∀ l ≤ m, ∀ y : Site (SequenceAverages.N0 S), S.ef y ∈ Ω l → S.ef y ∈ Ω' l := fun l hl y hy => hΩ l hl hy
    have hJ := H (setDomains S R' hR' Ω' h0 h1 h2 h3 h4) hSL hRM h hα hα0
    refine ⟨le_rfl, h.real, fun l hl hl1 μ ν x hx => ?_, fun l hl hl1 μ x hx => ?_, fun l hl μ ν x hμ hx hP => ?_, fun l hl μ x hx hint => ?_⟩
    · have hx' : ∀ y, y ∈ RetainedSmallField.fineSet S (Ω l) → y ∈ W ∩ {z | S.ef z ∈ Ω' l} := fun y hy => by
        have hy' : S.ef y ∈ Ω' l := hΩ l hl hy
        exact ⟨h.collar.mem hl1 hy', hy'⟩
      exact (h.plaq l hl μ ν x ⟨hx' _ hx.1, hx' _ hx.2.1, hx' _ hx.2.2.1, hx' _ hx.2.2.2⟩).trans (mul_le_mul_of_nonneg_right (hC1 l) (hsq l))
    · refine ((hJ l hl ((hα (hl.trans hmk)).trans hαc)).1 hl1 μ x ⟨?_, ?_⟩).trans (div_le_div_of_nonneg_right ((hC2 l).trans_eq (one_mul _).symm) (hs3 l))
      · exact hmem l hl _ hx.1
      · exact hmem l hl _ hx.2
    · subst hSL
      refine (IsLayerCritical.plaq_start (T := setDomains S R' hR' Ω' h0 h1 h2 h3 h4) ((Nat.mul_le_mul_right _ (by norm_num)).trans hRM) hα hα0 h hl (hmem l hl x hx)
        ⟨hXW _ hP.1, hXW _ hP.2.1, hXW _ hP.2.2.1, hXW _ hP.2.2.2⟩).trans (mul_le_mul_of_nonneg_right (hC3 l) (hsq l))
    · exact ((hJ l hl ((hα (hl.trans hmk)).trans hαc)).2 μ x (hmem l hl x hx) (WalkFamilies.isInteriorBond_mono (fun y hy => hXW y hy) hint)).trans ((hC2 l).trans_eq (one_mul _).symm)

omit [NeZero N] in
/-- **The gauge fields of the roots of a step are regular in the layers**, with the numbers `𝔅.reg`, if those of the first and the third kind are. -/
theorem isLayerRegular_of_mem_stepRoots {α : ℕ → ℝ} (h : ∀ r ∈ layerRoots (N := N) hG S α 𝔅, IsLayerRegular hG S 𝔅.Kreg 𝔅.reg r.P) : ∀ r ∈ stepRoots (N := N) hG S α 𝔅, IsLayerRegular hG S 𝔅.Kreg 𝔅.reg r.P := fun r hr => by
  suffices H : IsLayerRegular hG S 𝔅.Kreg 𝔅.reg (selfRoot hG S r.P.j r.P.Ω r.P.X r.P.U).P from H.below le_rfl (fun _ _ => subset_rfl) subset_rfl rfl fun _ _ => le_rfl
  obtain ⟨m, Ω, X, U, he, h0, ha, hr⟩ := (exists_of_mem_stepRoots 𝔅 hr).1
  rw [he]
  rcases hr with h1 | ⟨-, -, h1⟩ | h1
  · exact h _ ⟨m, Ω, X, U, rfl, h0, ha, .inl h1⟩
  · exact h1
  · exact h _ ⟨m, Ω, X, U, rfl, h0, ha, .inr h1⟩

omit [NeZero N] in
/-- **`lem:gauge-margin` for the roots**: the gauge fields of roots which are regular in the layers are regular on the margins of the interior domains, of a width of at most
`20Ma_j`. -/
theorem hasRegularRoots_of_layerRegular {𝓡 : Set (Root S N)} {K : ℝ} {α d : ℕ → ℝ} (h : ∀ r ∈ 𝓡, IsLayerRegular hG S K α r.P) (hα : ∀ l, 0 ≤ α l)
    (hd : ∀ j, d j ≤ 20 * ((S.L : ℝ) ^ S.mM * sp S.L S.k j)) : HasRegularRoots hG 𝓡 d (fun l => K * α l) := fun r hr j Ω X hj hb hint => by
  have hr' := h r hr
  have hsub : RetainedSmallField.fineSet S (extSet S X (d j)) ⊆ RetainedSmallField.fineSet S (r.P.Ω j) := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hy
    exact hb.seq j le_rfl (hint x hx _ ((dist_comm _ _).le.trans (hxy.trans (hd j))))
  exact ⟨r.P.U, fun _ _ _ => rfl, fun μ x _ => hr'.real μ x,
    fun μ ν x hx => (hr'.plaq j hb.scale hj μ ν x ⟨hsub hx.1, hsub hx.2.1, hsub hx.2.2.1, hsub hx.2.2.2⟩).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hα j) hr'.one_le) (sq_nonneg _)),
    fun μ x hx _ => hr'.current j hb.scale hj μ x ⟨hsub hx.1, hsub hx.2⟩⟩

/-- **What the formations use of the roots** holds for the roots of a step, if the constants of their currents are small against the radii: `16C_JK_rβ_l ≤ ρ_{0,l}`. The real point of every root,
also of a configuration of a chain, is a critical gauge field, so that no root is excepted. -/
theorem isRootClass_stepRoots {Q : PairSetting hG S} {ρ : StepRadii} (hc : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {Kr : ℝ} {α β : ℕ → ℝ}
    (h : ∀ r ∈ stepRoots (N := N) hG S α 𝔅, IsLayerRegular hG S Kr β r.P) (hβ : ∀ l ≤ S.k, 16 * ρ.CJ * (Kr * β l) ≤ ρ.ρ₀ l) : IsRootClass Q ρ (stepRoots hG S α 𝔅) ∅ where
  zero := by
    intro r hr
    obtain ⟨m, Ω, X, U, he, h0, -⟩ := (exists_of_mem_stepRoots 𝔅 hr).1
    have e1 := congrArg Root.P he
    injection e1 with a1 a2 a3 a4 a5 a6
    rw [a2]; exact h0
  anti := by
    intro r hr
    obtain ⟨m, Ω, X, U, he, -, ha, -⟩ := (exists_of_mem_stepRoots 𝔅 hr).1
    have e1 := congrArg Root.P he
    injection e1 with a1 a2 a3 a4 a5 a6
    rw [a1, a2]; exact ha
  current_eq := fun r hr => hr.2.2.2.1
  real_pair := fun r hr => by rw [(exists_of_mem_stepRoots 𝔅 hr).2.1]; exact ⟨rfl, rfl, rfl, rfl⟩
  real_mem := by
    intro r hr μ x
    have hU := (h r hr).real
    rw [(exists_of_mem_stepRoots 𝔅 hr).2.1]
    exact ⟨hU μ x, current_mem_lie hG (SequenceAverages.a0 S) hU μ x⟩
  real_root := fun r hr => criticalRoots_subset_stepRoots 𝔅 hr.1
  minimiser := by
    intro r hr _ s j Ω₁ X₁ hb hE
    have hreg : IsLayerRegular hG S Kr β (selfRoot hG S r.P.j r.P.Ω r.P.X r.P.U).P := (h r hr).below le_rfl (fun _ _ => subset_rfl) subset_rfl rfl fun _ _ => le_rfl
    have hmk : r.P.j ≤ S.k := by
      obtain ⟨m, Ω, X, U, he, -, -, hr'⟩ := (exists_of_mem_stepRoots 𝔅 hr).1
      have e1 := congrArg Root.P he
      injection e1 with a1 a2 a3 a4 a5 a6
      rw [a1]
      rcases hr' with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨R', hR', Ω', h0, h1, h2, h3, h4, -, -, W, -, h', -⟩
      · exact hk
      · exact hk
      · exact h'.le
    rw [(exists_of_mem_stepRoots 𝔅 hr).2.1]
    replace hb : IsBelow (selfRoot hG S r.P.j r.P.Ω r.P.X r.P.U).P j Ω₁ X₁ := ⟨hb.scale, hb.zero, hb.anti, hb.seq, hb.set⟩
    revert hE hreg hmk hb
    generalize r.P.j = m
    generalize r.P.Ω = Ω
    generalize r.P.X = X
    generalize r.P.U = U
    intro hE hreg hmk hb
    obtain ⟨Ub, J, hg, A', K, ψ, p, hq⟩ := hE
    have hCJ : 0 < ρ.CJ := zero_lt_one.trans_le hρ.one_le_CJ
    have hd : ∀ i ≤ j, 0 ≤ ρ.factor s j i * (ρ.ρ₀ i / ρ.CJ) := fun i hi => hρ.factor_mul_nonneg s hi (div_nonneg (hρ.ρ₀_nonneg i) hCJ.le)
    have h0 := (hq.zero_second hd).of_gauge (J' := 0) hc (fun i hi => hρ.factor_mul_nonneg s hi (hρ.ρ₁_nonneg i)) fun _ _ _ => rfl
    refine ⟨hg, 0, 0, 0, current (aC S) hG U, { h0 with
      p_mem := fun μ x _ => G.lie_subset_lieC (current_mem_lie hG (SequenceAverages.a0 S) hreg.real μ x)
      second := fun μ x hI => ?_
      p_sup := fun i x hx μ hI => ?_ }⟩
    · have h1 := h0.second μ x hI
      have h2 : Ds2 (aC S) U (0 : Form2 N (SequenceAverages.N0 S)) μ x + D0 (aC S) U (0 : Form0 N (SequenceAverages.N0 S)) μ x = 0 := (add_zero _).symm.trans h1.symm
      exact (zero_add _).symm.trans (congrArg (· + current (aC S) hG U μ x) h2.symm)
    · have h1 := hreg.currentIn i (hx.le.trans hb.scale) μ x (hb.seq i hx.le hx.mem) (WalkFamilies.isInteriorBond_mono (fun _ hy => hb.set hy) hI)
      have h2 := hβ i ((hx.le.trans hb.scale).trans hmk)
      have h3 : Kr * β i ≤ 1 / 16 * (ρ.ρ₀ i / ρ.CJ) := by
        rw [← mul_div_assoc, le_div_iff₀ hCJ]
        linarith only [h2]
      exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (hρ.factor_mem s hx.le).1 (div_nonneg (hρ.ρ₀_nonneg i) hCJ.le)))
  chain := fun r hr => absurd hr (notMem_empty r)

/-- **The properties of the roots of a step** in the form in which the new `𝐑`-terms, the new boundary terms, and the collected terms use them: with numbers `c > 0` and `C ≥ 1`,
which depend on `L` and the group, the class has the margins of the width `R₁L^{m₁}a_j`, its gauge fields are regular in the layers with the numbers `𝔅.reg` and the constant `𝔅.Kreg ≥ 1` for the currents, those of the first and the third kind with the numbers `Cα_l`, and it has the properties used by the formations, if `α` is
nondecreasing with `α_k ≤ c` and `Cα_l ≤ 𝔅.reg l`. The numbers are also constants of the currents of critical gauge fields (`LayerCurrentHold`). -/
theorem exists_stepRoots (hG : G.LieInput) (hGc : IsClosed G.mats) (hc : G.carrier ≤ G.complexified) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ LayerCurrentHold (N := N) hG L c C ∧ ∀ (S : SeqDom), S.L = L → ∀ {α : ℕ → ℝ}, Monotone α → 0 ≤ α 0 → α S.k ≤ c → ∀ 𝔅 : RootBases (Tor (ellT S.L S.mT)) (Site (SequenceAverages.N0 S)) (Config N (SequenceAverages.N0 S)), 1 ≤ 𝔅.Kreg → (∀ l, C * α l ≤ 𝔅.reg l) →
      (∀ {R₁ m₁ : ℕ}, R₁ * S.L ^ m₁ ≤ 20 * S.L ^ S.mM →
        HasRegularRoots hG (stepRoots (N := N) hG S α 𝔅) (fun j => (R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j) fun l => 𝔅.Kreg * 𝔅.reg l) ∧
      (∀ r ∈ stepRoots (N := N) hG S α 𝔅, IsLayerRegular hG S 𝔅.Kreg 𝔅.reg r.P) ∧ (∀ r ∈ layerRoots (N := N) hG S α 𝔅, IsLayerRegular hG S 1 (fun l => C * α l) r.P) ∧
      ∀ {Q : PairSetting hG S} {ρ : StepRadii}, ρ.IsValid N S.L → (∀ l ≤ S.k, 16 * ρ.CJ * (𝔅.Kreg * 𝔅.reg l) ≤ ρ.ρ₀ l) → IsRootClass Q ρ (stepRoots hG S α 𝔅) ∅ := by
  obtain ⟨c, C, hc0, hC, hJ, H⟩ := exists_layerRoots_regular (N := N) hG hGc L hL
  refine ⟨c, C, hc0, hC, hJ, fun S hSL α hα hα0 hαc 𝔅 hK hreg => ?_⟩
  have hr0 : ∀ l, 0 ≤ C * α l := fun l => mul_nonneg (zero_le_one.trans hC) (hα0.trans (hα (Nat.zero_le l)))
  have h₁ := H S hSL hα hα0 hαc 𝔅
  have h := isLayerRegular_of_mem_stepRoots 𝔅 fun r hr => ((h₁ r hr).mono fun l _ => hreg l).mono_const hK fun l _ => (hr0 l).trans (hreg l)
  refine ⟨fun {R₁ m₁} hR => hasRegularRoots_of_layerRegular h (fun l => (hr0 l).trans (hreg l)) fun j => ?_,
    h, h₁, fun hρ hβ => isRootClass_stepRoots 𝔅 hc hρ h hβ⟩
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Lattices.sp_pos S.Lpos j).le
  exact_mod_cast hR

end CoreLean.WilsonLoop

end
