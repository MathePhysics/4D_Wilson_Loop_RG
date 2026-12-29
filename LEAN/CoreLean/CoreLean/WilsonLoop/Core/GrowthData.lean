module

public import CoreLean.WilsonLoop.Core.GrowthFields
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical

/-!
# The minimisers of two sequences with the same data, and the minimiser of the cut sequence

Core (`BALABAN_CORE.tex`), the proof of `lem:stage-coercive`, steps (1)–(3), for a sequence `D` and the sequence `D'` grown from it at the index `j + 1`.
Let `U`, `U'` be the minimisers for data `V`, `V'` which agree on the common layers, `V'` being the average `M(V_j)` on the new bonds.
Let `U₀` be the minimiser of `D'` cut off above `j + 1` for the averages of `U`.

* `MinimiserConstants.IsGrowthData`: the setting.
* `MinimiserConstants.IsGrowthData.isRegularData_averages`, `MinimiserConstants.IsGrowthData.isMinimal_truncate`: the averages of `U` are regular, and `U` is a minimal field of the sequence cut off above `j` for them.
* `MinimiserConstants.IsGrowthData.isGrowthTriple`: the three minimisers satisfy `DomainSeq.IsGrowthTriple`.
* `MinimiserConstants.IsGrowthData.action_le`: `U₀` is a competitor for `U'`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- The sequence cut off above `n + 1` grows from the one cut off above `n`. -/
theorem isGrowthAt_truncate_succ (D : DomainSeq S e he R) (n : ℕ) : (D.truncate n).IsGrowthAt (D.truncate (n + 1)) n where
  Ω_eq_of_ne i hi := by
    rcases Nat.lt_or_ge n i with h | h
    · rw [truncate_Ω_of_lt h, truncate_Ω_of_lt (by omega)]
    · rw [truncate_Ω_of_le h, truncate_Ω_of_le (by omega)]
  Ω_subset := by rw [truncate_Ω_of_lt (Nat.lt_succ_self n)]; exact empty_subset _

/-- Growth at the index `j + 1` does not change the sequence cut off above `j`. -/
theorem IsGrowthAt.truncate_eq {D D' : DomainSeq S e he R} {j : ℕ} (h : D.IsGrowthAt D' j) : D'.truncate j = D.truncate j :=
  DomainSeq.ext <| funext fun i ↦ by
    rcases Nat.lt_or_ge j i with hi | hi
    · rw [truncate_Ω_of_lt hi, truncate_Ω_of_lt hi]
    · rw [truncate_Ω_of_le hi, truncate_Ω_of_le hi, h.Ω_eq_of_ne i (by omega)]

/-- **A field of a cut sequence with the averages of `F` is one of the sequences cut off later** (Core, the proof of `lem:stage-coercive`, step (2)): its averages on the higher layers are averages of its averages, and each index costs a factor `L³` of the regularity. -/
theorem mem_truncate_add {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} (D : DomainSeq S e he R) (hRM : 2 * S.L ≤ R * S.L ^ e) {Z : Finset (Site S.size)} (hZ : ∀ n, (D.truncate n).ContainsLayerBlocks Z) {F : GField G S.size}
    {X : SupportField G Z} {q : ℕ} {α : ℝ} (hα : 0 ≤ α) (hX : X ∈ regularFields (D.truncate q) Z hG α) (hXF : X ∈ fieldsWithData hr (D.truncate q) Z (Data.averages hr F)) (i : ℕ) :
    X ∈ regularFields (D.truncate (q + i)) Z hG (((S.L : ℝ) ^ 3) ^ i * α) ∧ X ∈ fieldsWithData hr (D.truncate (q + i)) Z (Data.averages hr F) := by
  induction i with
  | zero => simpa using ⟨hX, hXF⟩
  | succ i ih =>
    have hg := D.isGrowthAt_truncate_succ (q + i)
    have hαi : 0 ≤ ((S.L : ℝ) ^ 3) ^ i * α := by positivity
    refine ⟨?_, ?_⟩
    · have := hg.regularFields_subset hαi ih.1
      rwa [← mul_assoc, ← pow_succ'] at this
    · by_cases hk : q + i + 1 ≤ S.k
      · refine hg.fieldsWithData_subset hRM hk (hZ _) (hZ _) (fun _ _ _ _ _ _ _ ↦ rfl) (fun c _ _ _ _ ↦ ?_) ih.2
        rw [Data.averages_apply_of_le hr _ hk, Data.averages_apply_of_le hr _ (by omega : q + i ≤ S.k), fieldAverage_succ_eq_stepAverage]
      · have : D.truncate (q + (i + 1)) = D.truncate (q + i) := by
          rw [D.truncate_eq_self_of_Ω_succ_eq_empty (D.Ω_eq_empty _ (by omega)), D.truncate_eq_self_of_Ω_succ_eq_empty (D.Ω_eq_empty _ (by omega))]
        rw [this]; exact ih.2

end DomainSeq

namespace MinimiserConstants

/-- **The data of a sequence and of the sequence grown from it** (Core, `lem:stage-coercive`, for two sequences): `D'` grows from `D` at the index `j + 1`, its last domain has the index `p`, `Z` is a support of both, and the data `V`, `V'` are regular with the constant `ε`, agree on the common layers, and `V'` is the average `M(V_j)` on the new bonds.
The transports of `V_j` in the new part of the domain are within `η'` of `id`. -/
structure IsGrowthData {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D D' : DomainSeq S e he R) {j : ℕ} (hj : j + 1 ≤ S.k) (p : ℕ)
    (Z : Finset (Site S.size)) (V V' : Data G S) (ε η' : ℝ) : Prop where
  fits : K.Fits D
  fits' : K.Fits D'
  support : ∃ (h : K.eM₁ ≤ S.mT + S.k) (W : D.Support K.eM₁ h K.R₂), W.sites = Z
  one_le : 1 ≤ j
  growth : D.IsGrowthAt D' j
  le_top : j + 1 ≤ p
  Ω_eq_empty : D'.Ω (p + 1) = ∅
  ε_nonneg : 0 ≤ ε
  η_nonneg : 0 ≤ η'
  regular : IsRegularData hr D Z V ε
  regular' : IsRegularData hr D' Z V' ε
  eq_data : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ D'.layerBonds i hi → (S.cells i hi).centre b.2 ∈ Z → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ Z → V' i b.1 b.2 = V i b.1 b.2
  eq_average : ∀ b ∈ D'.layerBonds (j + 1) hj, b ∉ D.layerBonds (j + 1) hj → (S.cells (j + 1) hj).centre b.2 ∈ Z → (S.cells (j + 1) hj).centre (b.2 + unit _ b.1) ∈ Z →
    V' (j + 1) b.1 b.2 = stepAverage S hr j hj (V j) b.1 b.2
  transport_near : ∀ z : Site (S.cellNum j), (S.cells j (by omega)).centre z ∈ D'.Ω (j + 1) \ D.Ω (j + 1) →
    ‖((((TransportRule.mean S hr hG).transport j hj (V j) z : G.carrier) : GLN) : Mat) - 1‖ ≤ η'

/-- The minimiser of the mean rule at the numbers `K`. -/
abbrev minimiser {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (Z : Finset (Site S.size)) (V : Data G S) : SupportField G Z :=
  axialMinimiser hr D Z hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V

/-- The averages of a minimiser, as data. -/
abbrev minimiserAverages {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (Z : Finset (Site S.size)) (V : Data G S) : Data G S :=
  Data.averages hr ((K.minimiser hr hG D Z V).extend V.background)

theorem minimiserAverages_apply {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (Z : Finset (Site S.size)) (V : Data G S) {i : ℕ} (hi : i ≤ S.k) :
    K.minimiserAverages hr hG D Z V i = fieldAverage S hr i hi ((K.minimiser hr hG D Z V).extend V.background) := Data.averages_apply_of_le hr _ hi

namespace IsGrowthData

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D D' : DomainSeq S e he R} {j : ℕ} {hj : j + 1 ≤ S.k} {p : ℕ}
  {Z : Finset (Site S.size)} {V V' : Data G S} {ε η' : ℝ}

omit [NeZero R] in
theorem Ω_one_eq (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') : D'.Ω 1 = D.Ω 1 := h.growth.Ω_eq_of_ne 1 (by have := h.one_le; omega)

omit [NeZero R] in
/-- `Z` is a support of every sequence whose first domain lies in `Ω₁`. -/
theorem exists_support (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') {D₁ : DomainSeq S e he R} (hD : D₁.Ω 1 ⊆ D.Ω 1) : ∃ (h : K.eM₁ ≤ S.mT + S.k) (W : D₁.Support K.eM₁ h K.R₂), W.sites = Z := by
  obtain ⟨h₁, W, hW⟩ := h.support
  exact ⟨h₁, W.ofΩOneSubset hD, hW⟩

/-- The hypotheses of `thm:minimiser` hold for every sequence whose first domain lies in `Ω₁`. -/
theorem minimiserHyp (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (hK : K.IsMinimalOrbit hr hG) {D₁ : DomainSeq S e he R} (hD : D₁.Ω 1 ⊆ D.Ω 1) : D₁.MinimiserHyp hr Z hG K.a₀v K.a₁v K.B₃ := by
  obtain ⟨h₁, W, rfl⟩ := h.exists_support hD
  exact hK.minimiserHyp ⟨h.fits.L_eq, h.fits.eM₁_le, h.fits.R₂_mul_le, h.fits.ten_mul_lt⟩ W

omit [NeZero R] in
theorem Ω_one_subset (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') : D.Ω 1 ⊆ Z := by
  obtain ⟨h₁, W, rfl⟩ := h.support
  exact fun x hx ↦ W.mem_of_dinf_le x x hx (by simp)

omit [NeZero R] in
/-- The blocks of the bonds which meet a domain lie in `Z`. -/
theorem bondCells_subset (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') {D₁ : DomainSeq S e he R} (hD : D₁.Ω 1 ⊆ D.Ω 1) {i : ℕ} (hi : i ≤ S.k) (hi1 : 1 ≤ i) {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ S.bondsMeeting i hi (D₁.Ω i)) :
    S.bondCells hi b ⊆ Z := by
  obtain ⟨h₁, W, rfl⟩ := h.exists_support hD
  exact W.bondCells_subset_sites h.fits.two_mul_L_le h.fits.two_le_R₂_mul hi hi1 le_rfl hb

omit [NeZero N] in
/-- The averages on a bond whose blocks lie in `Z` do not depend on the continuation. -/
theorem _root_.CoreLean.WilsonLoop.fieldAverage_extend_eq_of_subset {r : ℝ} (hr : G.IsLogRadius r) {S : Scales} {Z : Finset (Site S.size)} (X : SupportField G Z) (B B' : GField G S.size) {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (hb : S.bondCells hi b ⊆ Z) :
    fieldAverage S hr i hi (X.extend B) b.1 b.2 = fieldAverage S hr i hi (X.extend B') b.1 b.2 :=
  fieldAverage_apply_congr_of_bondCells S hr hi b fun _ _ hx hx' ↦ SupportField.extend_congr B B' X (mem_bondsIn.2 ⟨hb hx, hb hx'⟩)

/-- The minimiser of the first sequence is regular for the grown sequence and has its data (Core, `lem:stage-action`). -/
theorem mem_growth (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (hK : K.IsMinimalOrbit hr hG) (hε : ε ≤ K.a₁v) :
    K.minimiser hr hG D Z V ∈ regularFields D' Z hG (S.L ^ 3 * (K.B₃ * ε)) ∧ K.minimiser hr hG D Z V ∈ fieldsWithData hr D' Z V' := by
  have H := h.minimiserHyp hK (D₁ := D) subset_rfl
  have H' := h.minimiserHyp hK (D₁ := D') h.Ω_one_eq.subset
  have hU := H.axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) h.ε_nonneg hε h.regular
  exact ⟨h.growth.regularFields_subset (mul_nonneg K.B₃_nonneg h.ε_nonneg) hU.1, h.growth.fieldsWithData_subset H.two_mul_L_le hj H.containsLayerBlocks H'.containsLayerBlocks h.eq_data h.eq_average hU.2⟩

/-- **`U₀` is a competitor for `U'`** (Core, the proof of `lem:stage-coercive`, step (2)). -/
theorem action_le (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (hK : K.IsMinimalOrbit hr hG) (hε : ε ≤ K.a₁v) {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) (hε₂a : ε₂ ≤ K.a₁v)
    (hV₀ : IsRegularData hr (D'.truncate (j + 1)) Z (K.minimiserAverages hr hG D Z V) ε₂) (hp : ((S.L : ℝ) ^ 3) ^ (p - (j + 1)) * (K.B₃ * ε₂) ≤ K.a₀v) :
    (K.minimiser hr hG D' Z V').action ≤ (K.minimiser hr hG (D'.truncate (j + 1)) Z (K.minimiserAverages hr hG D Z V)).action := by
  have H' := h.minimiserHyp hK (D₁ := D') h.Ω_one_eq.subset
  have H₀ := fun n ↦ h.minimiserHyp hK (D₁ := D'.truncate n) ((D'.truncate_Ω_subset n 1).trans h.Ω_one_eq.subset)
  have hU₀ := (H₀ (j + 1)).axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) hε₂ hε₂a hV₀
  have h1 := D'.mem_truncate_add H'.two_mul_L_le (fun n ↦ (H₀ n).containsLayerBlocks) (mul_nonneg K.B₃_nonneg hε₂) hU₀.1 hU₀.2 (p - (j + 1))
  rw [show j + 1 + (p - (j + 1)) = p by have := h.le_top; omega, D'.truncate_eq_self_of_Ω_succ_eq_empty h.Ω_eq_empty] at h1
  refine isMinOn_iff.1 (H'.isMinimal_axialMinimiser (TransportRule.mean S hr hG) (h.regular'.mono hε)).2 _ ⟨regularFields_mono hp h1.1, fun i hi b hb hb₁ hb₂ ↦ ?_⟩
  have hbZ := H'.containsLayerBlocks i hi b hb hb₁ hb₂
  rw [fieldAverage_extend_eq_of_subset hr _ _ (K.minimiserAverages hr hG D Z V).background hi hbZ, h1.2 i hi b hb hb₁ hb₂, Data.averages_apply_of_le hr _ hi, fieldAverage_extend_eq_of_subset hr _ _ V'.background hi hbZ]
  exact (h.mem_growth hK hε).2 i hi b hb hb₁ hb₂

/-- **The averages of `U` are regular data** of every sequence with smaller domains (Core, `prop:regular-averages`(ii)). -/
theorem isRegularData_averages (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (hK : K.IsMinimalOrbit hr hG) (hε : ε ≤ K.a₁v) (hc : (S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)) ≤ regAvgSmallConst G r S.L) {D₁ : DomainSeq S e he R}
    (hD : ∀ i, D₁.Ω i ⊆ D'.Ω i) : IsRegularData hr D₁ Z (K.minimiserAverages hr hG D Z V) (2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)))) :=
  have H₁ := h.minimiserHyp hK (D₁ := D₁) ((hD 1).trans h.Ω_one_eq.subset)
  isRegularData_averages_extend_of_mem_regularFields hr D₁ H₁.two_mul_L_le H₁.hasCollar D' hD subset_rfl hG
    (mul_nonneg (by positivity) (mul_nonneg K.B₃_nonneg h.ε_nonneg)) hc (h.mem_growth hK hε).1 _

/-- **`U` is a minimal field of the sequence cut off above `j`, for its own averages** (Core, `prop:comparison`(i)). -/
theorem isMinimal_truncate (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (hK : K.IsMinimalOrbit hr hG) (hε : ε ≤ K.a₁v) (hc : (S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)) ≤ regAvgSmallConst G r S.L)
    (hε₂ : 2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε))) ≤ K.a₁v) :
    IsMinimal hr ((D'.truncate (j + 1)).truncate j) Z hG K.a₀v (K.minimiserAverages hr hG D Z V) (K.minimiser hr hG D Z V) := by
  have H := h.minimiserHyp hK (D₁ := D) subset_rfl
  have hsub : ∀ i, ((D'.truncate (j + 1)).truncate j).Ω i ⊆ D.Ω i := fun i ↦ by
    rcases Nat.lt_or_ge j i with hi | hi
    · rw [DomainSeq.truncate_Ω_of_lt hi]; exact empty_subset _
    · rw [DomainSeq.truncate_Ω_of_le hi, DomainSeq.truncate_Ω_of_le (by omega), h.growth.Ω_eq_of_ne i (by omega)]
  have H₁ := h.minimiserHyp hK (hsub 1)
  have hB : 0 ≤ (S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)) := mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg K.B₃_nonneg h.ε_nonneg))
  have key := H.minimalOrbit.isMinimal_restrict_extend_of_Ω_subset H₁.minimalOrbit.criticalOrbit (V' := K.minimiserAverages hr hG D Z V) hsub H.two_mul_L_le H₁.two_mul_L_le H.hasCollar H₁.hasCollar subset_rfl H₁.containsLayerBlocks
    (ε₁ := max ε (2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε))))) (h.ε_nonneg.trans (le_max_left _ _)) (max_le hε hε₂) (h.regular.mono (le_max_left _ _))
    ((h.isRegularData_averages hK hε hc fun i ↦ ((D'.truncate (j + 1)).truncate_Ω_subset _ i).trans (D'.truncate_Ω_subset _ i)).mono (le_max_right _ _))
    (H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) (h.regular.mono hε))
  rw [SupportField.restrict_extend] at key
  refine key fun i hi b hb hb₁ hb₂ ↦ ?_
  rw [K.minimiserAverages_apply hr hG D Z V hi]
  exact fieldAverage_extend_eq_of_subset hr _ _ _ hi (H₁.containsLayerBlocks i hi b hb hb₁ hb₂)

/-- The transports of the averages of a minimiser in `Ω_{j+1}` are trivial (Core, `eq:axial-gauge`). -/
theorem transport_eq_one (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (hK : K.IsMinimalOrbit hr hG) {D₁ : DomainSeq S e he R} (hD : D₁.Ω 1 ⊆ D.Ω 1) {V₁ : Data G S} (hV₁ : IsRegularData hr D₁ Z V₁ K.a₁v)
    {z : Site (S.cellNum j)} (hz : (S.cells j (by omega)).centre z ∈ D₁.Ω (j + 1)) :
    (TransportRule.mean S hr hG).transport j hj (supportAverage S hr j (by omega) (K.minimiser hr hG D₁ Z V₁)) z = 1 := by
  have H₁ := h.minimiserHyp hK hD
  have hax : D₁.IsAxialGauge (TransportRule.mean S hr hG) hr ((K.minimiser hr hG D₁ Z V₁).extend V₁.background) := H₁.isAxialGaugeOn_axialMinimiser (TransportRule.mean S hr hG) hV₁
  rw [← hax.transport_fieldAverage_eq_one hj hz]
  refine TransportRule.transport_congr _ j hj _ _ z (Scales.eqOnBlock_of_forall_mem_bondsMeeting (D₁.isUnion_cells hj) ((D₁.centre_mem_iff_centre_parent hj z).1 hz) fun b hb ↦ ?_)
  exact fieldAverage_extend_eq_of_subset hr _ _ _ (by omega) (h.bondCells_subset hD (by omega) h.one_le (Scales.bondsMeeting_mono (D₁.Ω_anti j.le_succ) hb))

/-- The averages of a field with the data `V₁` on the bonds of the layers of the orders `i ≥ 1`. -/
theorem average_eq_data (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') {D₁ : DomainSeq S e he R} (hD : D₁.Ω 1 ⊆ D.Ω 1) {X : SupportField G Z} {V₁ : Data G S} (hX : X ∈ fieldsWithData hr D₁ Z V₁) (B : GField G S.size) {i : ℕ} (hi : i ≤ S.k) (hi1 : 1 ≤ i)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D₁.layerBonds i hi) : fieldAverage S hr i hi (X.extend B) b.1 b.2 = V₁ i b.1 b.2 := by
  have hbZ := h.bondCells_subset hD hi hi1 (Scales.mem_bondsMeeting.2 (D₁.mem_layerBonds.1 hb).1)
  rw [fieldAverage_extend_eq_of_subset hr _ _ V₁.background hi hbZ]
  exact hX i hi b hb (hbZ (S.centre_mem_bondCells_left hi b)) (hbZ (S.centre_mem_bondCells_right hi b))

omit [NeZero R] in
/-- The averages on the bonds of the layers of the orders `i ≥ 1` do not depend on the continuation. -/
theorem fieldAverage_extend_eq (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') {D₁ : DomainSeq S e he R} (hD : D₁.Ω 1 ⊆ D.Ω 1) {X : SupportField G Z} (B B' : GField G S.size) {i : ℕ} (hi : i ≤ S.k) (hi1 : 1 ≤ i)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D₁.layerBonds i hi) : fieldAverage S hr i hi (X.extend B) b.1 b.2 = fieldAverage S hr i hi (X.extend B') b.1 b.2 :=
  fieldAverage_extend_eq_of_subset hr _ _ _ hi (h.bondCells_subset hD hi hi1 (Scales.mem_bondsMeeting.2 (D₁.mem_layerBonds.1 hb).1))

/-- The averages of `U` as data, on the layers of the orders `i ≥ 1` of a sequence with a smaller first domain. -/
theorem average_eq_averages (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') {D₁ : DomainSeq S e he R} (hD : D₁.Ω 1 ⊆ D.Ω 1) (B : GField G S.size) {i : ℕ} (hi : i ≤ S.k) (hi1 : 1 ≤ i) {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D₁.layerBonds i hi) :
    fieldAverage S hr i hi ((K.minimiser hr hG D Z V).extend B) b.1 b.2 = K.minimiserAverages hr hG D Z V i b.1 b.2 := by
  rw [K.minimiserAverages_apply hr hG D Z V hi]
  exact fieldAverage_extend_eq_of_subset hr _ _ _ hi (h.bondCells_subset hD hi hi1 (Scales.mem_bondsMeeting.2 (D₁.mem_layerBonds.1 hb).1))

/-- In the new part of the domain the transports of `M^j(U)` are those of the data `V_j`. -/
theorem transport_eq_data (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (hK : K.IsMinimalOrbit hr hG) (hε : ε ≤ K.a₁v) {z : Site (S.cellNum j)} (hz : (S.cells j (by omega)).centre z ∈ D'.Ω (j + 1) \ D.Ω (j + 1)) :
    (TransportRule.mean S hr hG).transport j hj (supportAverage S hr j (by omega) (K.minimiser hr hG D Z V)) z = (TransportRule.mean S hr hG).transport j hj (V j) z := by
  have hU := (h.minimiserHyp hK (D₁ := D) subset_rfl).axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) h.ε_nonneg hε h.regular
  obtain ⟨hz₁, hz₂⟩ := mem_sdiff.1 hz
  refine TransportRule.transport_congr _ j hj _ (V j) z fun b hb ↦ ?_
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  replace hb₁ := mem_children.1 hb₁
  replace hb₂ := mem_children.1 hb₂
  -- the block of `z` lies in `Ω_j` and off `Ω_{j+1}`, where `M^j(U) = V_j`
  have hin : ∀ w : Site (S.cellNum j), parent (S.cells j (by omega)) (S.cells (j + 1) hj) w = parent (S.cells j (by omega)) (S.cells (j + 1) hj) z →
      (S.cells j (by omega)).centre w ∈ D.Ω j ∧ (S.cells j (by omega)).centre w ∉ D.Ω (j + 1) := fun w hw ↦ by
    rw [D'.centre_mem_iff_centre_parent hj] at hz₁
    rw [D.centre_mem_iff_centre_parent hj] at hz₂
    refine ⟨?_, by rwa [D.centre_mem_iff_centre_parent hj, hw]⟩
    rw [← h.growth.Ω_eq_of_ne j (by omega)]
    exact D'.Ω_anti j.le_succ ((D'.centre_mem_iff_centre_parent hj w).2 (by rwa [hw]))
  exact h.average_eq_data subset_rfl hU.2 1 _ h.one_le (D.mem_layerBonds.2 ⟨Or.inl (hin _ hb₁).1, (hin _ hb₁).2, (hin _ hb₂).2⟩)

/-- **The three minimisers** (Core, the proof of `lem:stage-coercive`, steps (1)–(3)). -/
theorem isGrowthTriple (h : K.IsGrowthData hr hG D D' hj p Z V V' ε η') (hK : K.IsMinimalOrbit hr hG) (hε : ε ≤ K.a₁v) (hc : (S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)) ≤ regAvgSmallConst G r S.L)
    (hε₂ : 2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε))) ≤ K.a₁v) {α : ℝ} (hα₁ : S.L ^ 3 * (K.B₃ * ε) ≤ α) (hα₂ : K.B₃ * (2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)))) ≤ α) :
    D.IsGrowthTriple hr hG D' hj Z α η' (K.minimiser hr hG D Z V) (K.minimiser hr hG D' Z V') (K.minimiser hr hG (D'.truncate (j + 1)) Z (K.minimiserAverages hr hG D Z V)) := by
  have H := h.minimiserHyp hK (D₁ := D) subset_rfl
  have H' := h.minimiserHyp hK (D₁ := D') h.Ω_one_eq.subset
  have hT1 : (D'.truncate (j + 1)).Ω 1 ⊆ D.Ω 1 := (D'.truncate_Ω_subset _ 1).trans h.Ω_one_eq.subset
  have H₀ := h.minimiserHyp hK hT1
  have hBε : 0 ≤ K.B₃ * ε := mul_nonneg K.B₃_nonneg h.ε_nonneg
  have hε₂0 : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε))) := by positivity
  have hV₀ := h.isRegularData_averages hK hε hc (D'.truncate_Ω_subset (j + 1))
  have hUg := h.mem_growth hK hε
  have hU' := H'.axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) h.ε_nonneg hε h.regular'
  have hU₀ := H₀.axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) hε₂0 hε₂ hV₀
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hα₀ : K.B₃ * ε ≤ α := (le_mul_of_one_le_left hBε (one_le_pow₀ hL1)).trans hα₁
  refine
    { one_le := h.one_le, growth := h.growth, two_mul_L_le := H.two_mul_L_le, Ω_one_subset := h.Ω_one_eq.subset.trans h.Ω_one_subset, α_nonneg := hBε.trans hα₀, η_nonneg := h.η_nonneg
      mem := regularFields_mono hα₁ hUg.1, mem' := regularFields_mono hα₀ hU'.1, mem₀ := regularFields_mono hα₂ hU₀.1
      eq_layer' := fun b hb ↦ (h.average_eq_data h.Ω_one_eq.subset hUg.2 1 _ h.one_le hb).trans (h.average_eq_data h.Ω_one_eq.subset hU'.2 1 _ h.one_le hb).symm
      eq_layer₀ := fun b hb ↦ ?_, eq_average' := fun c hc' ↦ ?_, eq_average₀ := fun c hc' ↦ ?_
      transport := fun z hz ↦ h.transport_eq_one hK subset_rfl (h.regular.mono hε) hz
      transport' := fun z hz ↦ h.transport_eq_one hK h.Ω_one_eq.subset (h.regular'.mono hε) hz
      transport₀ := fun z hz ↦ h.transport_eq_one hK hT1 (hV₀.mono hε₂) (by rwa [DomainSeq.truncate_Ω_of_le le_rfl])
      transport_near := fun z hz ↦ ?_ }
  · have hb' : b ∈ (D'.truncate (j + 1)).layerBonds j (by omega) := by rwa [D'.truncate_layerBonds_of_lt (Nat.lt_succ_self j)]
    exact (h.average_eq_averages hT1 1 _ h.one_le hb').trans (h.average_eq_data hT1 hU₀.2 1 _ h.one_le hb').symm
  · rw [← fieldAverage_succ_eq_stepAverage, ← fieldAverage_succ_eq_stepAverage]
    exact (h.average_eq_data h.Ω_one_eq.subset hUg.2 1 hj (by omega) hc').trans (h.average_eq_data h.Ω_one_eq.subset hU'.2 1 hj (by omega) hc').symm
  · have hc'' : c ∈ (D'.truncate (j + 1)).layerBonds (j + 1) hj := by
      rw [DomainSeq.layerBonds_eq_sdiff, DomainSeq.truncate_Ω_of_le le_rfl, DomainSeq.truncate_Ω_of_lt (by omega), Scales.bondsMeeting_empty, sdiff_empty]
      exact hc'
    rw [← fieldAverage_succ_eq_stepAverage, ← fieldAverage_succ_eq_stepAverage]
    exact (h.average_eq_averages hT1 1 hj (by omega) hc'').trans (h.average_eq_data hT1 hU₀.2 1 hj (by omega) hc'').symm
  · rw [h.transport_eq_data hK hε hz]; exact h.transport_near z hz

end IsGrowthData

end MinimiserConstants

end CoreLean.WilsonLoop

end
