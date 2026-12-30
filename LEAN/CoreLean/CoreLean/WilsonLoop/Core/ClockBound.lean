module

public import CoreLean.WilsonLoop.Core.CreditRunOperation
public import CoreLean.WilsonLoop.Core.QuietComponents
public import CoreLean.WilsonLoop.Core.StepWithoutFailures

/-!
# The bound of the clocks after an operation

Core (`BALABAN_CORE.tex`), the proof of `prop:large-field-factors`, step (2): after an operation the clock of a component is at most `N*_n - 1`.

* `Label.unionSites_subset_of_near`: an ordinary step joins two components at a distance of at most `311` cubes of `𝗋_n`.
* `StepFrame.Clocks.IsQuiet`: a component with the clock `b` satisfies the conditions (ii)-(iv) of `def:treated-components` over its last `b` orders.
* `StepFrame.Run.clocks_isQuiet`: this holds along a sequence of densities.
* `StepFrame.Run.clock_succ_le_maxClock`: the bound of the clocks.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm HistoryTests

variable {C : CubeSystem}

/-- At an ordinary step the side of the cubes grows by the factor `L`. -/
theorem CubeSystem.r_side_succ_div_of_ordinary {j : ℕ} (hj : j + 1 ≤ C.k) (h : ¬C.IsRareStep j) : (C.r (j + 1) hj).side / (C.r j (Nat.le_of_succ_le hj)).side = C.L := by
  have h1 : (C.r (j + 1) hj).side = (C.r j (Nat.le_of_succ_le hj)).side * C.L := by
    rw [CubeSystem.r_side, CubeSystem.r_side, (C.not_isRareStep_iff hj).1 h, pow_succ, ← mul_assoc]
  rw [h1, Nat.mul_div_cancel_left _ (C.r j (Nat.le_of_succ_le hj)).side_pos]

theorem CubeSystem.componentSigma_le (j : ℕ) : C.componentSigma j ≤ 100 := by
  unfold CubeSystem.componentSigma
  split_ifs <;> norm_num

namespace Label

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}

/-- **The set `S(X)` of an old component lies in the new region of large fields** (Core, `def:step-regions`). -/
theorem componentStep_subset_compl_newΛ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) : componentStep (C.pi n hk.le) (C.r (n + 1) hk) X ⊆ σ.newΛᶜ := fun c hc ↦ by
  obtain ⟨P, -, Q, -, hPQ⟩ := mem_newRegions.1 σ.region.2
  have h1 : c ∈ enlargeIter 2 (enlargeIter 8 (meet (C.pi n hk.le) (C.r (n + 1) hk) X)) := by
    rw [enlargeIter_enlargeIter]
    exact hc
  obtain ⟨e, he, hec⟩ := mem_enlargeIter.1 h1
  refine mem_compl.2 fun h2 ↦ ?_
  have h3 := mem_shrink.1 (σ.newΛ_subset_shrink_two h2) e hec.symm
  rw [← hPQ] at h3
  exact notMem_newΩ_iff.2 (Or.inr (Or.inr (enlargeIter_mono (meet_mono (subset_of_mem_touchComponents hX)) 8 he))) h3

/-- **A component of the new region which contains a cube of `S(X)` contains `X`.** -/
theorem unionSites_subset_of_mem_componentStep {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) {Y : Finset (C.pi (n + 1) (ℓ.step σ hLR).ord_le).Idx} (hY : Y ∈ (ℓ.step σ hLR).largeComponents)
    {c : (C.r (n + 1) hk).Idx} (hc : c ∈ componentStep (C.pi n hk.le) (C.r (n + 1) hk) X) (hcY : c ∈ compCubes σ hLR Y) :
    componentStep (C.pi n hk.le) (C.r (n + 1) hk) X ⊆ compCubes σ hLR Y ∧ (C.pi n ℓ.ord_le).unionSites X ⊆ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites Y := by
  have h1 : componentStep (C.pi n hk.le) (C.r (n + 1) hk) X ⊆ compCubes σ hLR Y :=
    ((isTouchConn_of_mem_largeComponents hX).isConn_componentStep (C.pi_side_dvd_r_succ hk)).isTouchConn.subset_of_mem_touchComponents (componentStep_subset_compl_newΛ hX) (compCubes_mem hY) ⟨c, mem_inter.2 ⟨hc, hcY⟩⟩
  refine ⟨h1, fun x hx ↦ ?_⟩
  rw [← unionSites_compCubes hY, mem_unionSites]
  exact h1 (subset_enlargeIter 10 _ (mem_unionSites.1 (unionSites_subset_meet (C.pi_side_dvd_r_succ hk) X hx)))

/-- The cubes of `𝗋_{n+1}` which contain the cubes of `𝗋_n` of an old component are cubes of the component which contains it. -/
theorem parent_mem_compCubes {X : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (C.pi (n + 1) (ℓ.step σ hLR).ord_le).Idx} (hY : Y ∈ (ℓ.step σ hLR).largeComponents) {a : (C.r n ℓ.ord_le).Idx}
    (ha : a ∈ cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites Y) :
    parent (C.r n hk.le) (C.r (n + 1) hk) a ∈ compCubes σ hLR Y := by
  obtain ⟨x, hx, rfl⟩ := mem_cover.1 ha
  have h2 : (C.pi n hk.le).centre x ∈ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites Y := hXY (mem_unionSites.2 (by rwa [cubeOf_centre]))
  rw [← unionSites_compCubes hY, mem_unionSites, cubeOf_centre_eq_parent (C.pi_side_dvd_r_succ hk)] at h2
  rw [parent_parent (C.pi_side_dvd_r hk.le) (C.r_side_dvd_r_of_le (Nat.le_succ n) hk)]
  exact h2

/-- Every old component lies in a component of the new region. -/
theorem exists_component_step (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) :
    ∃ Y ∈ (ℓ.step σ hLR).largeComponents, (C.pi n ℓ.ord_le).unionSites X ⊆ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites Y := by
  obtain ⟨d, hd⟩ := nonempty_of_mem_largeComponents hX
  have hx : (C.pi n hk.le).centre d ∈ (C.pi n ℓ.ord_le).unionSites X := mem_unionSites.2 (by rwa [cubeOf_centre])
  have hxZ := Z_subset_step_Z σ hLR (unionSites_subset_Z_of_mem_largeComponents hX hx)
  have hY := compAt_mem_largeComponents hxZ
  exact ⟨_, hY, (unionSites_subset_of_mem_componentStep hX hY (subset_enlargeIter 10 _ (mem_unionSites.1 (unionSites_subset_meet (C.pi_side_dvd_r_succ hk) X hx))) ((cubeOf_mem_compCubes_iff hY hxZ).2 rfl)).2⟩

/-- **An ordinary step joins near components** (Core, the proof of `prop:large-field-factors`, step (2)): if two components of `Z_n` contain cubes of `𝗋_n` whose coordinates differ by at most `311`, a component of the new region which contains
the one contains the other. -/
theorem unionSites_subset_of_near (hL : 28 ≤ C.L) (ho : ¬C.IsRareStep n) {X X' : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) (hX' : X' ∈ ℓ.largeComponents) {a b : (C.r n ℓ.ord_le).Idx}
    (ha : a ∈ cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X) (hb : b ∈ cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X') (hab : Near 311 a b) {Y : Finset (C.pi (n + 1) (ℓ.step σ hLR).ord_le).Idx}
    (hY : Y ∈ (ℓ.step σ hLR).largeComponents) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites Y) :
    (C.pi n ℓ.ord_le).unionSites X' ⊆ (C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites Y := by
  have hd := C.r_side_dvd_r_of_le (Nat.le_succ n) hk
  have hpar : ∀ {Z : Finset (C.pi n ℓ.ord_le).Idx} {c : (C.r n ℓ.ord_le).Idx}, c ∈ cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) Z → parent (C.r n hk.le) (C.r (n + 1) hk) c ∈ meet (C.pi n hk.le) (C.r (n + 1) hk) Z := fun {Z c} hc ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_cover.1 hc
    rw [parent_parent (C.pi_side_dvd_r hk.le) hd]
    exact cover_subset_meet Z (mem_cover.2 ⟨x, hx, rfl⟩)
  have h1 : Near (10 + 10) (parent (C.r n hk.le) (C.r (n + 1) hk) a) (parent (C.r n hk.le) (C.r (n + 1) hk) b) := Near.parent_of_le hd (by
    rw [CubeSystem.r_side_succ_div_of_ordinary hk ho]
    omega) hab
  obtain ⟨m, ham, hmb⟩ := h1.exists_mid
  have haY := parent_mem_compCubes hY ha hXY
  have hmX : m ∈ componentStep (C.pi n hk.le) (C.r (n + 1) hk) X := mem_enlargeIter.2 ⟨_, hpar ha, ham⟩
  have hmY := (unionSites_subset_of_mem_componentStep hX hY (subset_enlargeIter 10 _ (hpar ha)) haY).1 hmX
  exact (unionSites_subset_of_mem_componentStep hX' hY (mem_enlargeIter.2 ⟨_, hpar hb, hmb.symm⟩) hmY).2

end Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {Φ : StepFrame C G}

namespace StepFrame

/-- **The conditions which a positive clock gives** (Core, the proof of `prop:large-field-factors`, step (2)): a component with the clock `b > 0` satisfies the conditions (ii)-(iv) of `def:treated-components` from the order `n + 1 - b` on. -/
def Clocks.IsQuiet {n : ℕ} {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn} (clk : Clocks ϱ) : Prop :=
  ∀ i X b, X ∈ (ϱ.density.term i).label.largeComponents → clk i X b → b < n ∧ (0 < b → (ϱ.density.term i).label.IsQuietSince X (n + 1 - b) ∧
    ∀ q : C.HistorySlot n hn, q.sites ⊆ (C.pi n hn).unionSites X → n + 1 - b ≤ (q.1 : ℕ) + 1 → ¬Density.OperationMarks.historyMark.IsRemaining (ϱ.index i q))

section Step

variable {n : ℕ} {hk : n < C.k} {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} {clk : Clocks ϱ}

/-- **The conditions of the clocks after a step** (Core, the proof of `prop:large-field-factors`, step (2)). -/
theorem Clocks.IsQuiet.step (h : clk.IsQuiet) (hidx : ∀ i (q : C.HistorySlot n hk.le), ¬q.sites ⊆ (ϱ.density.term i).label.Z n → ϱ.index i q = .trivial) (hK : 0 < Φ.K₁) (hK1 : Φ.K₁ ≤ 1) (hϑ : 0 < Φ.s.ϑ n)
    (hϑc : (Φ.c.ϑ n).toReal = Φ.s.ϑ n) : (Φ.IsFreshClock K a clk ϱ').IsQuiet := by
  rintro i' X b - ⟨i, p, d, hX, hform, hindex, hb⟩
  have hlab : (ϱ'.density.term i').label = stepLabel d.T p.region p.R p.newΛ := congrArg (fun t : FormedTerm C G (n + 1) ↦ t.1.label) hform
  obtain ⟨-, hold, hplain⟩ := IsStepChild.exists_formed (Φ := Φ) (K := K) (a := a) (i := i) (i' := i') ⟨p, ⟨d, hform⟩, hindex⟩
  by_cases hc : d.failures ⟨X, hX⟩ = 0 ∧ C.IsSmallComponent hk (cover (C.pi (n + 1) hk) (C.r (n + 1) hk) X) ∧ #(ϱ.componentsIn i ((C.pi (n + 1) hk).unionSites X)) = 1
  swap
  · rw [ite_eq_right hc] at hb
    exact ⟨by omega, fun h1 ↦ absurd hb h1.ne'⟩
  rw [ite_eq_left hc] at hb
  obtain ⟨Z, hZ, b₁, hb₁, rfl⟩ := hb
  obtain ⟨hf, hsmall, hcard⟩ := hc
  obtain ⟨hZm, hZX⟩ := mem_filter.1 hZ
  obtain ⟨hb₁n, hq⟩ := h i Z b₁ hZm hb₁
  have hr : (C.r n hk.le).IsUnion ((ϱ.density.term i).label.Z n) := (ϱ.density.term i).formation.confinedRelics.isUnion_r_Z_self
  -- the only old component in `X`
  have huniq : ∀ Z' ∈ ϱ.componentsIn i ((C.pi (n + 1) hk).unionSites X), Z' = Z := fun Z' hZ' ↦ by
    obtain ⟨Z₀, hZ₀⟩ := card_eq_one.1 hcard
    rw [hZ₀, mem_singleton] at hZ hZ'
    rw [hZ', hZ]
  have hXZ : (ϱ.density.term i).label.Z n ∩ (C.pi (n + 1) hk).unionSites X = (C.pi n hk.le).unionSites Z := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ mem_inter.2 ⟨unionSites_subset_Z_of_mem_largeComponents hZm hx, hZX hx⟩⟩
    obtain ⟨hxZ, hxX⟩ := mem_inter.1 hx
    have hxm := compAt_mem_largeComponents hxZ
    have hx0 := mem_unionSites_compAt hxZ
    have h1 : (ϱ.density.term i).label.compAt x ∈ ϱ.componentsIn i ((C.pi (n + 1) hk).unionSites X) :=
      mem_filter.2 ⟨hxm, (d.stepComp_inl_eq_iff hX ⟨_, hxm⟩).1 ((stepComp_inl d.T (X := ⟨_, hxm⟩) hx0).trans (compAt_eq_of_mem hX hxX))⟩
    rw [← huniq _ h1]
    exact hx0
  -- the shape of `X`
  have hcube : IsSmall 100 (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X) := fun μ ↦ (hsmall μ).trans (CubeSystem.componentSigma_le _)
  obtain ⟨-, hshape⟩ := d.compCubes_eq_of_failures_eq_zero hK hK1 hϑ hϑc hr ⟨X, hX⟩ hf
  obtain ⟨h1, h2⟩ := hshape ⟨⟨Z, hZm⟩, (d.stepComp_inl_eq_iff hX ⟨Z, hZm⟩).2 hZX⟩ fun Z' ↦ Subtype.ext (Subtype.ext (huniq _ (mem_filter.2 ⟨Z'.1.2, (d.stepComp_inl_eq_iff hX Z'.1).1 Z'.2⟩)))
  have hpiece : d.oldPiece ⟨X, hX⟩ ⟨⟨Z, hZm⟩, (d.stepComp_inl_eq_iff hX ⟨Z, hZm⟩).2 hZX⟩ = enlargeIter 10 (meet (C.pi n hk.le) (C.r (n + 1) hk) Z) :=
    congrArg (enlargeIter 10) (meet_cover (C.pi_side_dvd_r hk.le) (C.r_side_dvd_r_of_le n.le_succ hk) (isUnion_r_of_mem_largeComponents hr hZm))
  have hhull : compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X = hull (enlargeIter 10 (meet (C.pi n hk.le) (C.r (n + 1) hk) Z)) := by
    rw [← hpiece]
    refine (h2 ?_).1
    by_contra h3
    exact h3 (h1 h3 ▸ hcube)
  have hquiet : (stepLabel d.T p.region p.R p.newΛ).IsQuietSince X (n + 1 - b₁) := by
    rcases Nat.eq_zero_or_pos b₁ with rfl | hpos
    · exact isQuietSince_self hX (hhull ▸ ⟨_, _, rfl⟩) hcube
    · have hZq := (hq hpos).1
      have hZbox : IsBox Z := by
        have h3 := hZq.isBox_inter n (by omega) le_rfl
        rw [inter_eq_right.2 (unionSites_subset_Z_of_mem_largeComponents hZm)] at h3
        exact isBox_of_isBox_unionSites h3
      refine hZq.step (by omega) hZm hX hXZ hcube ?_ (fun c hc ↦ d.notMem_region_iff_of_failures_eq_zero ⟨X, hX⟩ hf hc) fun e he ↦ d.sCube_notMem_of_failures_eq_zero hK hK1 hϑ hϑc ⟨X, hX⟩ hf (mem_inter.1 he).1
      exact hhull.trans (IsBox.hull_eq ((IsBox.meet (C.pi_side_dvd_r_succ hk) hZbox).enlargeIter 10))
  refine ⟨by omega, fun _ ↦ ⟨?_, fun q hqX hqb hrem ↦ ?_⟩⟩
  · rw [hlab, show n + 1 + 1 - (b₁ + 1) = n + 1 - b₁ by omega]
    exact hquiet
  · by_cases hqn : (q.1 : ℕ) + 1 = n + 1
    · exact Density.OperationMarks.not_isRemaining_of_mem_plain (hplain q hqn) hrem
    · obtain ⟨⟨m, hm⟩, c⟩ := q
      have hmn : m < n := by
        have : m + 1 ≠ n + 1 := hqn
        omega
      have hrem' : Density.OperationMarks.historyMark.IsRemaining (ϱ.index i ⟨⟨m, hmn⟩, c⟩) := hold ⟨⟨m, hmn⟩, c⟩ ▸ hrem
      have hqZ : CubeSystem.HistorySlot.sites (hn := hk.le) ⟨⟨m, hmn⟩, c⟩ ⊆ (ϱ.density.term i).label.Z n := by
        by_contra h3
        rw [hidx i _ h3] at hrem'
        exact Density.OperationMarks.not_isRemaining_of_mem_plain Density.OperationMarks.historyMark.trivial_mem hrem'
      have hqb' : n + 1 + 1 - (b₁ + 1) ≤ m + 1 := hqb
      exact (hq (by omega)).2 ⟨⟨m, hmn⟩, c⟩ (fun x hx ↦ hXZ.subset (mem_inter.2 ⟨hqZ hx, hqX hx⟩)) (show n + 1 - b₁ ≤ m + 1 by omega) hrem'

end Step

section Operation

variable {n : ℕ} {hn : n ≤ C.k} {op : ℕ → ROperationParams} {K : StepConsts G} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {ϱ ϱ' : IndexedDensity C G n hn} {clk : Clocks ϱ}

/-- **The clock after an operation**: a positive clock is the clock of the same component of the term from which the term is formed, on which the operation does not act. The components of the region of large fields are the same. -/
theorem IsOperationClock.exists_of_pos (H : Φ.IsOperationOf hL K op s₀ ϱ ϱ') (hpl : ∀ l, Density.OperationMarks.historyMark.PlainAt (ϱ.index l)) {i' : ϱ'.density.Index} {X : Finset (C.pi n hn).Idx} {b : ℕ} (hb : IsOperationClock (op n) clk ϱ' i' X b) (hpos : 0 < b) :
    ∃ i, clk i X b ∧ X ∉ ϱ.oldComponents (op n) i ∧ (ϱ'.density.term i').label.largeComponents = (ϱ.density.term i).label.largeComponents ∧
      ∃ ρ : (ϱ.density.term i).label.RChoice, ρ.treatable = ϱ.oldComponents (op n) i ∧ (ϱ'.density.term i').label = (ϱ.density.term i).label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n) ∧
        ∀ q : C.HistorySlot n hn, (∀ X ∈ ϱ.oldComponents (op n) i, (q.1 : ℕ) + 1 = n → ¬q.sites ⊆ (C.pi n hn).unionSites X) → ϱ'.index i' q = ϱ.index i q := by
  obtain ⟨p, hp, hidx, hb⟩ := hb
  split_ifs at hb with hc
  · exact absurd hb hpos.ne'
  obtain ⟨r, ρ, -, htr, hfirst, ⟨D, w, F, hF, 𝒜, S, hS, hweights, hkept, -, hform⟩, hidx', -⟩ := IsOperationChild.exists_term H hpl ⟨p, rfl, hp, hidx⟩
  have hlab : (ϱ'.density.term i').label = (ϱ.density.term p.1).label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n) := congrArg (fun t : FormedTerm C G n ↦ t.1.label) hform
  refine ⟨p.1, hb, hc, ?_, ρ, htr, hlab, hidx'⟩
  ext Y
  rw [hlab]
  exact Label.mem_largeComponents_rLabel.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [hfirst]; exact notMem_empty Y⟩⟩

/-- **The conditions of the clocks after an operation** (Core, the proof of `prop:large-field-factors`, step (2)). -/
theorem Clocks.IsQuiet.operation (h : clk.IsQuiet) (H : Φ.IsOperationOf hL K op s₀ ϱ ϱ') (hpl : ∀ l, Density.OperationMarks.historyMark.PlainAt (ϱ.index l)) (hn0 : 0 < n) : (IsOperationClock (op n) clk ϱ').IsQuiet := by
  intro i' X b hX hb
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · exact ⟨hn0, fun h1 ↦ absurd h1 (lt_irrefl 0)⟩
  obtain ⟨i, hbi, hXo, hcomp, ρ, htr, hlab, hidx⟩ := IsOperationClock.exists_of_pos H hpl hb hpos
  have hXm : X ∈ (ϱ.density.term i).label.largeComponents := hcomp ▸ hX
  obtain ⟨hbn, hq⟩ := h i X b hXm hbi
  obtain ⟨hquiet, hmark⟩ := hq hpos
  refine ⟨hbn, fun _ ↦ ⟨?_, fun q hqX hqb ↦ ?_⟩⟩
  · rw [hlab]
    exact hquiet.rLabel (ϱ.density.term i).formation.confinedRelics.isUnion_r_Z_self hXm fun ht ↦ hXo (htr ▸ ρ.subset_treatable ht)
  · rw [hidx q fun Y hY _ hqY ↦ ?_]
    · exact hmark q hqX hqb
    · obtain ⟨x, hx⟩ := q.sites_nonempty
      have hYm : Y ∈ (ϱ.density.term i).label.largeComponents := (Label.mem_smallOldComponents.1 (mem_filter.1 hY).1).mem_largeComponents
      exact hXo (eq_of_mem_unionSites_of_mem_largeComponents hYm hXm (hqY hx) (hqX hx) ▸ hY)

/-- **A component with a large clock on which the operation does not act is not free** (Core, the proof of `prop:large-field-factors`, step (2)). -/
theorem Clocks.IsQuiet.exists_near (h : clk.IsQuiet) (hs : 100 * (C.M * C.R n * C.L ^ n) < C.size) (hP : (op n).toOperationParams.IsActive C n) (hw : (op n).width ≤ 103) {i : ϱ.density.Index} {X : Finset (C.pi n hn).Idx} {b : ℕ}
    (hX : X ∈ (ϱ.density.term i).label.largeComponents) (hb : clk i X b) (hN : (op n).depth + 1 ≤ b) (hXo : X ∉ ϱ.oldComponents (op n) i) :
    ∃ X' ∈ (ϱ.density.term i).label.largeComponents, X' ≠ X ∧ ∃ c ∈ cover (C.pi n hn) (C.r n hn) X, ∃ c' ∈ cover (C.pi n hn) (C.r n hn) X', Near 311 c c' := by
  obtain ⟨hbn, hq⟩ := h i X b hX hb
  obtain ⟨hquiet, hmark⟩ := hq (by omega)
  have hle : n + 1 - b ≤ (op n).toOperationParams.oldOrder n := by
    unfold OperationParams.oldOrder
    omega
  have hquiet' := hquiet.mono hle
  by_contra! hcon
  refine hXo (mem_filter.2 ⟨Label.mem_smallOldComponents.2 (hquiet'.isSmallOld hX hP ?_ fun X' hX' hne ↦ ?_), fun q hqX hq1 _ ↦ hmark q hqX (hle.trans hq1)⟩)
  · have h1 := hquiet'.inCube_inter n (Nat.sub_le _ _) le_rfl
    rw [inter_eq_right.2 (unionSites_subset_Z_of_mem_largeComponents hX)] at h1
    exact h1.inShortBox hs
  · refine disjoint_left.2 fun e he he' ↦ ?_
    obtain ⟨c, hc, hce⟩ := mem_enlargeIter.1 he
    obtain ⟨c', hc', hce'⟩ := mem_enlargeIter.1 he'
    exact absurd ((hce.trans hce'.symm).mono (by omega)) (not_le.2 (hcon X' hX' hne c hc c' hc'))

end Operation

/-- **A positive clock after a step**: the component contains exactly one component of the old region, whose clock is smaller by one. -/
theorem IsFreshClock.exists_of_pos {n : ℕ} {hk : n < C.k} {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} {clk : Clocks ϱ} {i' : ϱ'.density.Index} {X : Finset (C.pi (n + 1) hk).Idx} {b : ℕ}
    (hb : Φ.IsFreshClock K a clk ϱ' i' X b) (hpos : 0 < b) :
    ∃ i Z b₁, b = b₁ + 1 ∧ clk i Z b₁ ∧ Z ∈ (ϱ.density.term i).label.largeComponents ∧ (C.pi n hk.le).unionSites Z ⊆ (C.pi (n + 1) hk).unionSites X ∧
      (∀ Z' ∈ (ϱ.density.term i).label.largeComponents, (C.pi n hk.le).unionSites Z' ⊆ (C.pi (n + 1) hk).unionSites X → Z' = Z) ∧
        ∃ (σ : (ϱ.density.term i).label.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)), (ϱ'.density.term i').label = (ϱ.density.term i).label.step σ hLR := by
  obtain ⟨i, p, d, hX, hform, -, hb⟩ := hb
  split_ifs at hb with hc
  · obtain ⟨Z, hZ, b₁, hb₁, rfl⟩ := hb
    obtain ⟨Z₀, hZ₀⟩ := card_eq_one.1 hc.2.2
    refine ⟨i, Z, b₁, rfl, hb₁, (mem_filter.1 hZ).1, (mem_filter.1 hZ).2, fun Z' hZ' hsub ↦ ?_, .ofCascade p.region p.R p.newΛ, d.T.hLR, congrArg (fun t : FormedTerm C G (n + 1) ↦ t.1.label) hform⟩
    have h1 : Z' ∈ ϱ.componentsIn i ((C.pi (n + 1) hk).unionSites X) := mem_filter.2 ⟨hZ', hsub⟩
    rw [hZ₀, mem_singleton] at hZ h1
    rw [h1, hZ]
  · exact absurd hb hpos.ne'

/-! ### A sequence of densities -/

/-- **The numbers in the bound of the clocks** (Core, the proof of `prop:large-field-factors`, step (2)), for the orders up to `n`. -/
structure IsClockSystem (Φ : StepFrame C G) (op : ℕ → ROperationParams) (n : ℕ) : Prop where
  K₁_pos : 0 < Φ.K₁
  K₁_le : Φ.K₁ ≤ 1
  ϑ_pos : ∀ j < n, 0 < Φ.s.ϑ j
  toReal_ϑ : ∀ j < n, (Φ.c.ϑ j).toReal = Φ.s.ϑ j
  /-- The cubes of side `100 M R_j a_j` do not wrap around the torus. -/
  lt_size : ∀ j ≤ n, 100 * (C.M * C.R j * C.L ^ j) < C.size
  /-- Two consecutive steps are not both rare. -/
  noConsecutive : C.NoConsecutiveRareFrom 0 C.k
  width_le : ∀ j, 1 ≤ j → j ≤ C.k → (op j).width ≤ 103
  /-- The depth is larger than its start. -/
  depth : ∀ j ≤ C.k, (∃ N₀, C.IsDepthStart j N₀) → C.depthStart j < (op j).depth
  /-- The start of the depth exists after `log_L R_{j-1} + 1` orders. -/
  exists_start : ∀ j ≤ C.k, Nat.log C.L (C.R (j - 1)) + 1 ≤ j → ∃ N₀, C.IsDepthStart j N₀

namespace Run

variable {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn)

include 𝓡 in
/-- **The conditions of the clocks along a sequence of densities.** -/
theorem clocks_isQuiet (hΦ : Φ.IsClockSystem op n) : ∀ j (hj : j ≤ n), (𝓡.clocks j hj).IsQuiet
  | 0, _ => fun i X _ hX _ ↦ absurd hX (by
      rw [largeComponents_eq_empty_of_Z_eq_empty (Label.Z_zero _)]
      exact notMem_empty X)
  | j + 1, hj => ((clocks_isQuiet hΦ j (Nat.le_of_succ_le hj)).step (𝓡.after_isConstructed j _).index_eq hΦ.K₁_pos hΦ.K₁_le (hΦ.ϑ_pos j hj) (hΦ.toReal_ϑ j hj)).operation (𝓡.isOperationOf j hj)
      (fun l ↦ (𝓡.isStepOf j hj).plainAt l) (Nat.succ_pos j)

/-- **The clocks after an operation are at most `N*_j - 1`** (Core, `prop:large-field-factors`, the proof, step (2)). -/
theorem clock_succ_le_maxClock (hΦ : Φ.IsClockSystem op n) {j : ℕ} (hj : j ≤ n) {i : (𝓡.after j hj).density.Index} {X : Finset (C.pi j (hj.trans hn)).Idx} (hX : X ∈ ((𝓡.after j hj).density.term i).label.largeComponents) {b : ℕ}
    (hb : 𝓡.clocks j hj i X b) : b + 1 ≤ CreditData.maxClock C op j := by
  by_contra! hlt
  have h3 : 3 ≤ CreditData.maxClock C op j := Nat.le_add_right 3 _
  have hbj := (𝓡.clocks_isQuiet hΦ j hj i X b hX hb).1
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + 1 + 1 := ⟨j - 3, by omega⟩
  have hpl : ∀ l (hl : l < n) i, Density.OperationMarks.historyMark.PlainAt ((𝓡.fresh l hl).index i) := fun l hl i ↦ (𝓡.isStepOf l hl).plainAt i
  -- the component of the order `m + 2`
  obtain ⟨i₂, hb₂, -, hcomp₂, -⟩ := IsOperationClock.exists_of_pos (𝓡.isOperationOf (m + 1 + 1) hj) (hpl _ _) hb (by omega)
  obtain ⟨i₁, X₁, b₁, rfl, hb₁, hX₁, hX₁X, huniq₁, σ₁, hLR₁, hlab₁⟩ := IsFreshClock.exists_of_pos hb₂ (by omega)
  -- the component of the order `m + 1`
  obtain ⟨i₁', hb₁', -, hcomp₁, -⟩ := IsOperationClock.exists_of_pos (𝓡.isOperationOf (m + 1) (Nat.le_of_succ_le hj)) (hpl _ _) hb₁ (by omega)
  obtain ⟨i₀, X₀, b₀, rfl, hb₀, hX₀, hX₀X, huniq₀, σ₀, hLR₀, hlab₀⟩ := IsFreshClock.exists_of_pos hb₁' (by omega)
  obtain ⟨i₀', hb₀', hX₀o, hcomp₀, -⟩ := IsOperationClock.exists_of_pos (𝓡.isOperationOf m (by omega)) (hpl _ _) hb₀ (by omega)
  -- the depth is defined at the order `m + 1`, and the clock exceeds it
  have hbm := (𝓡.clocks_isQuiet hΦ (m + 1) (by omega) i₀ X₀ b₀ hX₀ hb₀).1
  have hmk : m + 1 ≤ C.k := by omega
  have hν : CreditData.stepsToTreatment C op (m + 1) + 1 ≤ b₀ := by
    have h1 : CreditData.stepsToTreatment C op (m + 1) ≤ (Icc (max (m + 1 + 1 + 1 - 2) 1) C.k).sup (CreditData.stepsToTreatment C op) := le_sup (mem_Icc.2 ⟨by omega, hmk⟩)
    unfold CreditData.maxClock at hlt
    omega
  have hst : ∃ N₀, C.IsDepthStart (m + 1) N₀ := by
    by_contra hst
    rw [CreditData.stepsToTreatment, ite_eq_right hst] at hν
    exact hst (hΦ.exists_start (m + 1) hmk (by omega))
  rw [CreditData.stepsToTreatment, ite_eq_left hst] at hν
  have hP : (op (m + 1)).toOperationParams.IsActive C (m + 1) := by
    refine ⟨?_, C.depthStart (m + 1), (OperationParams.isStartDepth_iff_isDepthStart (by omega)).2 ⟨CubeSystem.isDepthStart_depthStart hst, hΦ.depth _ hmk hst⟩⟩
    unfold OperationParams.oldOrder
    omega
  -- a second component near `X₀`
  have hquiet := (𝓡.clocks_isQuiet hΦ m (by omega)).step (Φ := Φ) (K := K) (a := Φ.stepFactor (𝓡.fresh m (by omega))) (ϱ' := 𝓡.fresh m (by omega)) (𝓡.after_isConstructed m _).index_eq hΦ.K₁_pos hΦ.K₁_le (hΦ.ϑ_pos m (by omega))
    (hΦ.toReal_ϑ m (by omega))
  obtain ⟨X₀', hX₀', hne, c, hc, c', hc', hnear⟩ := hquiet.exists_near (hΦ.lt_size _ (by omega)) hP (hΦ.width_le _ (Nat.succ_pos m) hmk) (hcomp₀ ▸ hX₀) hb₀' hν hX₀o
  rw [← hcomp₀] at hX₀'
  have hX₁s := hX₁
  rw [hcomp₁, hlab₀] at hX₁s
  by_cases ho : C.IsRareStep (m + 1)
  · -- the component of the next order which contains it is another one, and the next step joins the two
    obtain ⟨Y, hY, hYsub⟩ := exists_component_step σ₀ hLR₀ hX₀'
    have hYne : Y ≠ X₁ := fun h ↦ hne (huniq₀ X₀' hX₀' (h ▸ hYsub))
    have hnear' := Near.parent (C.r_side_dvd_r_of_le (Nat.le_succ (m + 1)) (show m + 1 + 1 ≤ C.k by omega)) hnear
    have hYa := hY
    rw [← hlab₀, ← hcomp₁] at hYa
    have hXs := hX
    rw [hcomp₂, hlab₁] at hXs
    exact hYne (huniq₁ Y hYa (unionSites_subset_of_near hL (hΦ.noConsecutive (m + 1) (Nat.zero_le _) (by omega) ho) hX₁ hYa (parent_mem_compCubes hX₁s hc hX₀X) (parent_mem_compCubes hY hc' hYsub) hnear' hXs hX₁X))
  · exact hne (huniq₀ X₀' hX₀' (unionSites_subset_of_near hL ho hX₀ hX₀' hc hc' hnear hX₁s hX₀X))

end Run

end StepFrame

end CoreLean.WilsonLoop

end
