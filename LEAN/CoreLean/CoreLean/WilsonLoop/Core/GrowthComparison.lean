module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.StageAction
public import CoreLean.WilsonLoop.Core.StepOldData
public import CoreLean.WilsonLoop.Core.TwoMinimisers

/-!
# The minimisers of a sequence and of the sequence grown from it

Core (`BALABAN_CORE.tex`), the proof of `lem:stage-coercive`, step (3)(a), for two sequences of domains `D`, `D'` of which the second grows from the first at the index `j + 1`.
Let `F`, `F'` be the minimisers of `D`, `D'`, whose averages agree on the layers of `D` except on the layer `j`, where they differ by at most `β`.
On the bonds of `T^{(j+1)}` which meet `Ω_{j+2}` the averages of `F`, `F'` then differ by a small multiple of `β`, because `Ω_{j+2}` is far from the complement of `Ω_{j+1}`, and so from the bonds on which the data differ.
Hence the minimiser of the sequence `D'` cut off above `j + 1`, with the averages of `F` as its data on the layer `j + 1`, is close to `F'`.

* `MinimiserConstants.exists_norm_fieldAverage_sub_le`: two minimisers whose averages are close on all layers.
* `MinimiserConstants.exists_growth_norm_sub_le`: the minimiser of the cut sequence against `F'`.
-/

@[expose] public section

open Finset
open CoreLean.Blocks (dinf)
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- The cell of the order `i` of a point of `Ω_i` lies in `Ω_i`. -/
theorem mem_Ω_of_cubeOf_eq {i : ℕ} (hi : i ≤ S.k) {x w : Site S.size} (hx : x ∈ D.Ω i) (hw : (S.cells i hi).cubeOf w = (S.cells i hi).cubeOf x) : w ∈ D.Ω i := by
  rw [(D.isUnion_cells hi).mem_iff_centre, hw, ← (D.isUnion_cells hi).mem_iff_centre]
  exact hx

/-- The blocks of a bond of `T^{(i)}` which meets `Ω_{i+1}` lie in `Ω_i`. -/
theorem bondCells_subset_of_mem_bondsMeeting_succ (hRM : 2 ≤ R * S.L ^ e) {i : ℕ} (hi0 : 1 ≤ i) (hi : i + 1 ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ S.bondsMeeting i (by omega) (D.Ω (i + 1))) : S.bondCells (by omega) b ⊆ D.Ω i := by
  intro x hx
  have hL : 0 < S.L ^ i := pow_pos S.L_pos i
  have h2 : (S.L ^ i - 1) / 2 + S.L ^ i ≤ 2 * S.L ^ i := by omega
  have h3 : 2 * S.L ^ i ≤ R * S.L ^ e * S.L ^ i := Nat.mul_le_mul_right _ hRM
  rcases Scales.mem_bondsMeeting.1 hb with h | h
  · exact (D.sep i hi0 (by omega)).mem_of_dinf_le (by omega) h (((S.dinf_centre_le_of_mem_bondCells hx (Or.inl rfl)).trans h2).trans (by omega))
  · exact (D.sep i hi0 (by omega)).mem_of_dinf_le (by omega) h (((S.dinf_centre_le_of_mem_bondCells hx (Or.inr rfl)).trans h2).trans (by omega))

/-- The blocks of a bond of `T^{(i)}` have the diameter `2L^i` about the centre of its first end. -/
theorem _root_.CoreLean.WilsonLoop.Scales.dinf_centre_le_two_mul {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} {x : Site S.size} (hx : x ∈ S.bondCells hi b) :
    dinf x ((S.cells i hi).centre b.2) ≤ 2 * S.L ^ i := by
  have := S.dinf_centre_le_of_mem_bondCells hx (Or.inl rfl)
  have h0 : 0 < S.L ^ i := pow_pos S.L_pos i
  omega

/-- Two points of one cell of the order `i` are within `L^i`. -/
theorem _root_.CoreLean.WilsonLoop.Scales.dinf_le_of_cubeOf_eq {i : ℕ} (hi : i ≤ S.k) {x w : Site S.size} (h : (S.cells i hi).cubeOf w = (S.cells i hi).cubeOf x) : dinf w x ≤ S.L ^ i := by
  have h1 : ∀ u : Site S.size, dinf u ((S.cells i hi).centre ((S.cells i hi).cubeOf u)) ≤ (S.L ^ i - 1) / 2 := fun u ↦
    (CubeGrid.dinf_centre_le (g := S.cells i hi) (x := u) (c := (S.cells i hi).cubeOf u) (r := 0) fun μ ↦ by rw [sub_self]; exact (congrArg Int.natAbs (ZMod.valMinAbs_zero _)).le).trans_eq (by rw [mul_zero, add_zero]; rfl)
  have h2 := h1 w
  have h3 := h1 x
  rw [h] at h2
  rw [Blocks.dinf_comm] at h3
  have h4 := Blocks.dinf_triangle w ((S.cells i hi).centre ((S.cells i hi).cubeOf x)) x
  omega

/-- **The distances of the blocks of a bond which meets `Ω_{j+2}`** (Core, the proof of `lem:stage-coercive`, step (3)(a)): let `m` be the largest scale at the blocks of the bond, and `A` the union of the cells of the sequence, cut off above `m + 1`, at the points of the blocks.
Then `A` is far, in units of the cells of the order `m + 1`, from the complement of `Ω_{j+1}` and from the bonds of `T^{(m+1)}` which meet `Ω_{m+2}`. -/
theorem exists_far_of_mem_bondsMeeting (d : ℕ) (hRM : (d + 2) * S.L ^ 2 + 5 * S.L + 2 ≤ R * S.L ^ e) {j : ℕ} (hj : j + 1 ≤ S.k) {b : Fin 4 × Site (S.cellNum (j + 1))}
    (hb : b ∈ S.bondsMeeting (j + 1) hj (D.Ω (j + 2))) :
    ∃ (m : ℕ) (A : Finset (Site S.size)), j + 2 ≤ m ∧ A ⊆ D.Ω 1 ∧
      (∀ x ∈ S.bondCells hj b, j + 1 ≤ (D.truncate (m + 1)).toDomSeq.sc x ∧
        (S.cells _ ((D.truncate (m + 1)).toDomSeq.sc_le x)).sites ((S.cells _ ((D.truncate (m + 1)).toDomSeq.sc_le x)).cubeOf x) ⊆ A) ∧
      (∀ w ∈ A, ∀ z ∉ D.Ω (j + 1), (d + 2) * S.L ^ (m + 1) ≤ dinf w z) ∧
      ∀ w ∈ A, ∀ (hi : m + 1 ≤ S.k), ∀ b₂ ∈ S.bondsMeeting (m + 1) hi (D.Ω (m + 2)), (d + 2) * S.L ^ (m + 1) ≤ dinf w ((S.cells (m + 1) hi).centre b₂.2) := by
  have hL1 : 1 ≤ S.L := S.L_pos
  have hk2 : j + 2 ≤ S.k := by
    by_contra h
    rw [D.Ω_eq_empty _ (by omega), Scales.bondsMeeting_empty] at hb
    exact absurd hb (notMem_empty _)
  have hcell : S.bondCells hj b ⊆ D.Ω (j + 1) := D.bondCells_subset_of_mem_bondsMeeting_succ (by omega) (by omega) hk2 hb
  -- `m`, the largest scale at the blocks of `b`
  obtain ⟨x₀, hx₀, hmax⟩ := exists_max_image (S.bondCells hj b) D.toDomSeq.sc ⟨_, S.centre_mem_bondCells_left hj b⟩
  have hmem : ∀ x i, x ∈ D.Ω i ↔ i ≤ D.toDomSeq.sc x := fun x i ↦ D.mem_toDomSeq_Ω.symm.trans (D.toDomSeq.mem_iff x i)
  obtain ⟨m, hm⟩ : ∃ m, m = D.toDomSeq.sc x₀ := ⟨_, rfl⟩
  rw [← hm] at hmax
  have hm2 : j + 2 ≤ m := by
    rcases Scales.mem_bondsMeeting.1 hb with h | h
    · exact ((hmem _ _).1 h).trans (hmax _ (S.centre_mem_bondCells_left hj b))
    · exact ((hmem _ _).1 h).trans (hmax _ (S.centre_mem_bondCells_right hj b))
  have hmk : m ≤ S.k := hm ▸ D.toDomSeq.sc_le x₀
  have hx₀m : x₀ ∈ D.Ω m := (hmem _ _).2 hm.le
  obtain ⟨T, hT⟩ : ∃ T, T = D.truncate (m + 1) := ⟨_, rfl⟩
  have hTD : ∀ i, T.Ω i ⊆ D.Ω i := hT ▸ D.truncate_Ω_subset _
  have hTmem : ∀ x, x ∈ T.Ω (T.toDomSeq.sc x) := fun x ↦ T.mem_toDomSeq_Ω.1 ((T.toDomSeq.mem_iff x _).2 le_rfl)
  have hTsc : ∀ x ∈ S.bondCells hj b, j + 1 ≤ T.toDomSeq.sc x ∧ T.toDomSeq.sc x ≤ m := fun x hx ↦
    ⟨(T.toDomSeq.mem_iff x _).1 (T.mem_toDomSeq_Ω.2 (by rw [hT, truncate_Ω_of_le (by omega)]; exact hcell hx)), ((hmem x _).1 (hTD _ (hTmem x))).trans (hmax x hx)⟩
  obtain ⟨A, hAT⟩ : ∃ A, A = (S.bondCells hj b).biUnion fun x ↦ (S.cells _ (T.toDomSeq.sc_le x)).sites ((S.cells _ (T.toDomSeq.sc_le x)).cubeOf x) := ⟨_, rfl⟩
  have hA : ∀ w ∈ A, ∃ x ∈ S.bondCells hj b, dinf w x ≤ S.L ^ m := by
    intro w hw
    rw [hAT] at hw
    obtain ⟨x, hx, hwx⟩ := mem_biUnion.1 hw
    exact ⟨x, hx, (S.dinf_le_of_cubeOf_eq _ (CubeGrid.mem_sites.1 hwx)).trans (Nat.pow_le_pow_right S.L_pos (hTsc x hx).2)⟩
  refine ⟨m, A, hm2, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hAT] at hw
    obtain ⟨x, hx, hwx⟩ := mem_biUnion.1 hw
    exact D.Ω_anti (by have := (hTsc x hx).1; omega) (hTD _ (T.mem_Ω_of_cubeOf_eq _ (hTmem x) (CubeGrid.mem_sites.1 hwx)))
  · rw [← hT, hAT]
    exact fun x hx ↦ ⟨(hTsc x hx).1, subset_biUnion_of_mem (fun x ↦ (S.cells _ (T.toDomSeq.sc_le x)).sites ((S.cells _ (T.toDomSeq.sc_le x)).cubeOf x)) hx⟩
  · intro w hw z hz
    obtain ⟨x, hx, hwx⟩ := hA w hw
    have hs := D.sep (m - 1) (by omega) (by omega) z (mem_compl.2 fun h' ↦ hz (D.Ω_anti (by omega) h')) x₀ (by rw [show m - 1 + 1 = m by omega]; exact hx₀m)
    have e1 := S.dinf_centre_le_two_mul hj hx
    have e2 := S.dinf_centre_le_two_mul hj hx₀
    have e3 : S.L ^ (j + 1) ≤ S.L ^ m := Nat.pow_le_pow_right S.L_pos (by omega)
    have t1 := Blocks.dinf_triangle z w x₀
    have t2 := Blocks.dinf_triangle w x x₀
    have t3 := Blocks.dinf_triangle x ((S.cells (j + 1) hj).centre b.2) x₀
    rw [Blocks.dinf_comm z w] at t1
    rw [Blocks.dinf_comm ((S.cells (j + 1) hj).centre b.2) x₀] at t3
    have e4 : ((d + 2) * S.L ^ 2 + 5 * S.L) * S.L ^ (m - 1) ≤ R * S.L ^ e * S.L ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
    have e5 : ((d + 2) * S.L ^ 2 + 5 * S.L) * S.L ^ (m - 1) = (d + 2) * S.L ^ (m + 1) + 5 * S.L ^ m := by
      obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    omega
  · intro w hw hi b₂ h
    obtain ⟨x, hx, hwx⟩ := hA w hw
    have hk3 : m + 2 ≤ S.k := by
      by_contra h'
      rw [D.Ω_eq_empty _ (by omega), Scales.bondsMeeting_empty] at h
      exact absurd h (notMem_empty _)
    have hxΩ : x ∉ D.Ω (m + 1) := fun h' ↦ by have := ((hmem _ _).1 h').trans (hmax x hx); omega
    obtain ⟨y, hyb, hy⟩ : ∃ y ∈ S.bondCells hi b₂, y ∈ D.Ω (m + 1 + 1) := by
      rcases Scales.mem_bondsMeeting.1 h with h' | h'
      · exact ⟨_, S.centre_mem_bondCells_left hi b₂, h'⟩
      · exact ⟨_, S.centre_mem_bondCells_right hi b₂, h'⟩
    have hs := D.sep (m + 1) (by omega) (by omega) x (mem_compl.2 hxΩ) y hy
    have e1 := S.dinf_centre_le_two_mul hi hyb
    have t1 := Blocks.dinf_triangle x w y
    have t2 := Blocks.dinf_triangle w ((S.cells (m + 1) hi).centre b₂.2) y
    rw [Blocks.dinf_comm x w] at t1
    rw [Blocks.dinf_comm ((S.cells (m + 1) hi).centre b₂.2) y] at t2
    have e3 : S.L ^ m ≤ S.L ^ (m + 1) := Nat.pow_le_pow_right S.L_pos (by omega)
    have e6 : (d + 2) + 5 ≤ (d + 2) * S.L ^ 2 + 5 * S.L := add_le_add (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos 2)) (Nat.le_mul_of_pos_right _ S.L_pos)
    have e4 : ((d + 2) + 5) * S.L ^ (m + 1) ≤ R * S.L ^ e * S.L ^ (m + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul (d + 2)] at e4
    omega

end DomainSeq

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **Two minimisers whose averages are close on all layers of the smaller sequence** are close in its domains (Core, `prop:comparison`(ii) without the decay). -/
theorem exists_norm_fieldAverage_sub_le [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ (e₀ R₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ c > (0 : ℝ),
    ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D D₂ : DomainSeq S e he R), K.Fits D → K.Fits D₂ → (∀ i, D.Ω i ⊆ D₂.Ω i) →
    ∀ {h₁ h₂ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ h₁ K.R₂) (W₂ : D₂.Support K.eM₁ h₂ K.R₂), W₂.sites = W.sites →
    ∀ {V₁ V₂ : Data G S}, IsRegularData hr D W.sites V₁ c → IsRegularData hr D₂ W.sites V₂ c →
    ∀ {F₁ F₂ : GField G S.size}, F₁ = (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₁).extend V₁.background →
      F₂ = (axialMinimiser hr D₂ W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₂).extend V₂.background →
    ∀ {β : ℝ}, 0 ≤ β → β ≤ c →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        ‖((fieldAverage S hr i hi F₁ b.1 b.2 : GLN) : Mat) - (fieldAverage S hr i hi F₂ b.1 b.2 : GLN)‖ ≤ β) →
    ∀ {n : ℕ} (hn : n ≤ S.k), 1 ≤ n → ∀ b : Fin 4 × Site (S.cellNum n), S.bondCells hn b ⊆ D.Ω n →
      ‖((fieldAverage S hr n hn F₁ b.1 b.2 : GLN) : Mat) - (fieldAverage S hr n hn F₂ b.1 b.2 : GLN)‖ ≤ C * β := by
  obtain ⟨e₀, R₀, δ, C, hδ, hC, H⟩ := exists_norm_sub_le_of_close (N := N) hr hG L
  refine ⟨e₀, R₀, max 1 (2 * C), le_max_left _ _, fun K hK he₀ hR₀ ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H K hK he₀ hR₀
  refine ⟨c, hc, fun {S e he R _} D D₂ hKD hKD₂ hΩ {h₁ h₂} W W₂ hW V₁ V₂ hV₁ hV₂ F₁ F₂ hF₁ hF₂ β hβ hβc hcl n hn hn1 b hb ↦ ?_⟩
  have hD1 : D.Ω 1 ⊆ W.sites := fun x hx ↦ W.mem_of_dinf_le x x hx (by simp)
  have key := (H D D₂ D hKD hKD₂ hKD (fun _ ↦ subset_rfl) hΩ W W₂ W subset_rfl hW.ge hV₁ (hW ▸ hV₂) hF₁ (by rw [hW]; exact hF₂)
    (A := W.sites) subset_rfl (J := S.k) (D.Ω_eq_empty _ (Nat.lt_succ_self _)) (d := 0) le_rfl hβ le_rfl hβc
    fun i hi b' hb' h1 h2 ↦ ⟨hcl i hi b' hb' h1 h2, Or.inl (hcl i hi b' hb' h1 h2)⟩).1 hn b
    (fun x hx ↦ (D.toDomSeq.mem_iff x n).1 (D.mem_toDomSeq_Ω.2 (hb hx)))
    (fun x hx w hw ↦ by
      have hsc : 1 ≤ D.toDomSeq.sc x := hn1.trans ((D.toDomSeq.mem_iff x n).1 (D.mem_toDomSeq_Ω.2 (hb hx)))
      exact hD1 (D.Ω_anti hsc (D.mem_Ω_of_cubeOf_eq _ (D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x _).2 le_rfl)) (CubeGrid.mem_sites.1 hw))))
  refine key.trans ?_
  rw [mul_zero, Real.exp_zero, one_mul, ← two_mul, ← mul_assoc, mul_comm C 2]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hβ

/-- **The averages of order `j + 1` on the bonds which meet `Ω_{j+2}`** (Core, the proof of `lem:stage-coercive`, step (3)(a)): if the averages of the two minimisers agree on the layers of the smaller sequence other than the layer `j`, and differ there by at most `β`,
then they differ by at most `κβ` on the bonds of `T^{(j+1)}` which meet `Ω_{j+2}`, for `RM` large. -/
theorem exists_norm_fieldAverage_succ_sub_le [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ κ > (0 : ℝ), ∃ ϱ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ c > (0 : ℝ),
    ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D D₂ : DomainSeq S e he R), K.Fits D → K.Fits D₂ → (∀ i, D.Ω i ⊆ D₂.Ω i) → ϱ ≤ R * S.L ^ e →
    ∀ {h₁ h₂ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ h₁ K.R₂) (W₂ : D₂.Support K.eM₁ h₂ K.R₂), W₂.sites = W.sites →
    ∀ {V₁ V₂ : Data G S}, IsRegularData hr D W.sites V₁ c → IsRegularData hr D₂ W.sites V₂ c →
    ∀ {F₁ F₂ : GField G S.size}, F₁ = (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₁).extend V₁.background →
      F₂ = (axialMinimiser hr D₂ W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₂).extend V₂.background →
    ∀ {β : ℝ}, 0 ≤ β → β ≤ c → ∀ {j : ℕ} (hj : j + 1 ≤ S.k),
      (∀ i (hi : i ≤ S.k), i ≠ j → ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        fieldAverage S hr i hi F₁ b.1 b.2 = fieldAverage S hr i hi F₂ b.1 b.2) →
      (∀ b ∈ D.layerBonds j (by omega), (S.cells j (by omega)).centre b.2 ∈ W.sites → (S.cells j (by omega)).centre (b.2 + unit _ b.1) ∈ W.sites →
        ‖((fieldAverage S hr j (by omega) F₁ b.1 b.2 : GLN) : Mat) - (fieldAverage S hr j (by omega) F₂ b.1 b.2 : GLN)‖ ≤ β) →
    ∀ b ∈ S.bondsMeeting (j + 1) hj (D.Ω (j + 2)),
      ‖((fieldAverage S hr (j + 1) hj F₁ b.1 b.2 : GLN) : Mat) - (fieldAverage S hr (j + 1) hj F₂ b.1 b.2 : GLN)‖ ≤ κ * β := by
  obtain ⟨e₁, R₁, δ, C, hδ, hC, H⟩ := exists_norm_sub_le_of_close (N := N) hr hG L
  obtain ⟨e₂, R₂, C', hC', H'⟩ := exists_norm_fieldAverage_sub_le (N := N) hr hG L
  refine ⟨max e₁ e₂, max R₁ R₂, fun κ hκ ↦ ?_⟩
  -- the distance `d`
  obtain ⟨d, hd⟩ : ∃ d : ℕ, C * C' * Real.exp (-δ * d) ≤ κ := by
    have ht : Filter.Tendsto (fun d : ℕ ↦ C * C' * Real.exp (-δ * d)) Filter.atTop (nhds (C * C' * 0)) :=
      ((Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hδ) tendsto_natCast_atTop_atTop)).const_mul _)
    rw [mul_zero] at ht
    exact ((ht.eventually (gt_mem_nhds hκ)).exists).imp fun _ h ↦ h.le
  refine ⟨(d + 2) * L ^ 2 + 5 * L + 2, fun K hK he₀ hR₀ ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H K hK ((le_max_left _ _).trans he₀) ((le_max_left _ _).trans hR₀)
  obtain ⟨c', hc', H'⟩ := H' K hK ((le_max_right _ _).trans he₀) ((le_max_right _ _).trans hR₀)
  have hC0 : 0 < C' := one_pos.trans_le hC'
  refine ⟨min c c' / C', by positivity, fun {S e he R _} D D₂ hKD hKD₂ hΩ hϱ {h₁ h₂} W W₂ hW V₁ V₂ hV₁ hV₂ F₁ F₂ hF₁ hF₂ β hβ hβc j hj hij hjβ b hb ↦ ?_⟩
  have hcc : min c c' / C' ≤ min c c' := div_le_self (by positivity) hC'
  have hCβ : C' * β ≤ min c c' := by rw [mul_comm]; exact (le_div_iff₀ hC0).1 hβc
  have hLe : S.L = L := hKD.L_eq
  have hL1 : 1 ≤ S.L := S.L_pos
  rw [← hLe] at hϱ
  have hRM : 2 ≤ R * S.L ^ e := by omega
  have hD1 : D.Ω 1 ⊆ W.sites := fun x hx ↦ W.mem_of_dinf_le x x hx (by simp)
  -- the averages on all layers differ by at most `β`, and on every bond in the domains by `C'β`
  have hall : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
      ‖((fieldAverage S hr i hi F₁ b.1 b.2 : GLN) : Mat) - (fieldAverage S hr i hi F₂ b.1 b.2 : GLN)‖ ≤ β := by
    intro i hi b' hb' h1 h2
    by_cases h : i = j
    · subst h; exact hjβ b' hb' h1 h2
    · rw [hij i hi h b' hb' h1 h2, sub_self, norm_zero]; exact hβ
  have hdom := fun {n : ℕ} (hn : n ≤ S.k) (hn1 : 1 ≤ n) b hb ↦ H' D D₂ hKD hKD₂ hΩ W W₂ hW (hV₁.mono (hcc.trans (min_le_right _ _)))
    (hV₂.mono (hcc.trans (min_le_right _ _))) hF₁ hF₂ hβ ((hβc.trans hcc).trans (min_le_right _ _)) hall hn hn1 b hb
  obtain ⟨m, A, hm2, hA1, hA, hfar₁, hfar₂⟩ := D.exists_far_of_mem_bondsMeeting d hϱ hj hb
  have hreal : ∀ {a : ℕ}, (d + 2) * S.L ^ (m + 1) ≤ a → ((d : ℝ) + 2) * (S.L : ℝ) ^ (m + 1) ≤ a := fun h ↦ by exact_mod_cast h
  have hββ : β ≤ C' * β := le_mul_of_one_le_left hβ hC'
  have key := (H D D₂ (D.truncate (m + 1)) hKD hKD₂ (hKD.truncate _) (D.truncate_Ω_subset _) (fun i ↦ (D.truncate_Ω_subset _ i).trans (hΩ i)) W W₂
    (W.ofΩOneSubset (D.truncate_Ω_subset _ _)) subset_rfl hW.ge
    (hV₁.mono (hcc.trans (min_le_left _ _))) (hW.symm ▸ hV₂.mono (hcc.trans (min_le_left _ _))) hF₁ (show F₂ = _ by rw [hW]; exact hF₂)
    (A := A) (hA1.trans hD1) (J := m + 1) (DomainSeq.truncate_Ω_of_lt (Nat.lt_succ_self _)) (d := d) (β₁ := 0) (β₂ := C' * β) (Nat.cast_nonneg _) le_rfl (mul_nonneg hC0.le hβ) (hCβ.trans (min_le_left _ _)) ?_).1
      hj b (fun x hx ↦ (hA x hx).1) fun x hx ↦ (hA x hx).2
  · refine key.trans ?_
    rw [zero_add]
    calc C * (Real.exp (-δ * d) * (C' * β)) = C * C' * Real.exp (-δ * d) * β := by ring
      _ ≤ κ * β := mul_le_mul_of_nonneg_right hd hβ
  intro i hi b₂ hb₂ h1 h2
  have hlayer : b₂ ∈ D.layerBonds i hi → i ≠ j → ‖((fieldAverage S hr i hi F₁ b₂.1 b₂.2 : GLN) : Mat) - (fieldAverage S hr i hi F₂ b₂.1 b₂.2 : GLN)‖ ≤ 0 := fun h h' ↦ by
    rw [hij i hi h' b₂ h h1 h2, sub_self, norm_zero]
  rcases lt_trichotomy i (m + 1) with him | rfl | him
  · -- the layers below `m + 1`: the bonds of the layer `j` do not meet `Ω_{j+1}`
    rw [DomainSeq.truncate_layerBonds_of_lt D him] at hb₂
    refine ⟨(hall i hi b₂ hb₂ h1 h2).trans hββ, ?_⟩
    by_cases h : i = j
    · subst h
      exact Or.inr fun w hw ↦ hreal (hfar₁ w hw _ (D.mem_layerBonds.1 hb₂).2.1)
    · exact Or.inl (hlayer hb₂ h)
  · -- the layer `m + 1` of the cut sequence: the bonds which are not of this layer of `D` meet `Ω_{m+2}`
    by_cases h : b₂ ∈ S.bondsMeeting (m + 1) hi (D.Ω (m + 2))
    · have hk3 : m + 2 ≤ S.k := by
        by_contra h'
        rw [D.Ω_eq_empty _ (by omega), Scales.bondsMeeting_empty] at h
        exact absurd h (notMem_empty _)
      exact ⟨hdom hi (by omega) b₂ (D.bondCells_subset_of_mem_bondsMeeting_succ hRM (by omega) hk3 h), Or.inr fun w hw ↦ hreal (hfar₂ w hw hi b₂ h)⟩
    · have hb₃ : b₂ ∈ D.layerBonds (m + 1) hi := by
        rw [D.layerBonds_eq_sdiff]
        refine mem_sdiff.2 ⟨Scales.mem_bondsMeeting.2 ?_, h⟩
        have := ((D.truncate (m + 1)).mem_layerBonds.1 hb₂).1
        rwa [DomainSeq.truncate_Ω_of_le le_rfl] at this
      exact ⟨(hall _ hi b₂ hb₃ h1 h2).trans hββ, Or.inl (hlayer hb₃ (by omega))⟩
  · have := ((D.truncate (m + 1)).mem_layerBonds.1 hb₂).1
    rw [DomainSeq.truncate_Ω_of_lt him] at this
    exact absurd this (by simp)

/-- **The minimiser of the cut sequence against the minimiser of the grown sequence** (Core, the proof of `lem:stage-coercive`, step (3)(a)): let `D'` grow from `D` at the index `j + 1`, and let `F`, `F'` be the minimisers of `D`, `D'`, whose averages agree on the layers of `D` other than the layer `j`, and on the layer `j + 1` of `D'`, and differ by at most `β` on the layer `j` of `D`.
Let `F₀` be the minimiser of `D'` cut off above `j + 1`, with the averages of `F'` on the layers up to `j` and those of `F` on the layer `j + 1`.
Then `M^j(F₀)` and `M^j(F')` differ by at most `κβ` on the bonds in `Ω_j`, for `RM` large. -/
theorem exists_growth_norm_sub_le [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ κ > (0 : ℝ), ∃ ϱ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ c > (0 : ℝ),
    ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D D' : DomainSeq S e he R} {j : ℕ} (hj : j + 1 ≤ S.k), 1 ≤ j → D.IsGrowthAt D' j → K.Fits D → K.Fits D' → ϱ ≤ R * S.L ^ e →
    ∀ {h₁ h₂ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ h₁ K.R₂) (W' : D'.Support K.eM₁ h₂ K.R₂), W'.sites = W.sites →
    ∀ {V V' V₀ : Data G S}, IsRegularData hr D W.sites V c → IsRegularData hr D' W.sites V' c → IsRegularData hr (D'.truncate (j + 1)) W.sites V₀ c →
    ∀ {F F' F₀ : GField G S.size}, F = (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend V.background →
      F' = (axialMinimiser hr D' W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V').extend V'.background →
      F₀ = (axialMinimiser hr (D'.truncate (j + 1)) W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀).extend V₀.background →
    ∀ {β : ℝ}, 0 ≤ β → β ≤ c →
      (∀ i (hi : i ≤ S.k), i ≠ j → ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        fieldAverage S hr i hi F b.1 b.2 = fieldAverage S hr i hi F' b.1 b.2) →
      (∀ b ∈ D.layerBonds j (by omega), (S.cells j (by omega)).centre b.2 ∈ W.sites → (S.cells j (by omega)).centre (b.2 + unit _ b.1) ∈ W.sites →
        ‖((fieldAverage S hr j (by omega) F b.1 b.2 : GLN) : Mat) - (fieldAverage S hr j (by omega) F' b.1 b.2 : GLN)‖ ≤ β) →
      (∀ b ∈ D'.layerBonds (j + 1) hj, (S.cells (j + 1) hj).centre b.2 ∈ W.sites → (S.cells (j + 1) hj).centre (b.2 + unit _ b.1) ∈ W.sites →
        fieldAverage S hr (j + 1) hj F b.1 b.2 = fieldAverage S hr (j + 1) hj F' b.1 b.2) →
      (∀ i (hi : i ≤ S.k), i ≤ j → ∀ b ∈ (D'.truncate (j + 1)).layerBonds i hi, (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        fieldAverage S hr i hi F₀ b.1 b.2 = fieldAverage S hr i hi F' b.1 b.2) →
      (∀ b ∈ (D'.truncate (j + 1)).layerBonds (j + 1) hj, (S.cells (j + 1) hj).centre b.2 ∈ W.sites → (S.cells (j + 1) hj).centre (b.2 + unit _ b.1) ∈ W.sites →
        fieldAverage S hr (j + 1) hj F₀ b.1 b.2 = fieldAverage S hr (j + 1) hj F b.1 b.2) →
    ∀ b : Fin 4 × Site (S.cellNum j), S.bondCells (by omega) b ⊆ D'.Ω j →
      ‖((fieldAverage S hr j (by omega) F₀ b.1 b.2 : GLN) : Mat) - (fieldAverage S hr j (by omega) F' b.1 b.2 : GLN)‖ ≤ κ * β := by
  obtain ⟨e₁, R₁, C, hC, H⟩ := exists_norm_fieldAverage_sub_le (N := N) hr hG L
  obtain ⟨e₂, R₂, H'⟩ := exists_norm_fieldAverage_succ_sub_le (N := N) hr hG L
  have hC0 : 0 < C := one_pos.trans_le hC
  refine ⟨max e₁ e₂, max R₁ R₂, fun κ hκ ↦ ?_⟩
  obtain ⟨ϱ, H'⟩ := H' (min 1 (κ / C)) (lt_min one_pos (by positivity))
  refine ⟨ϱ, fun K hK he₀ hR₀ ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H K hK ((le_max_left _ _).trans he₀) ((le_max_left _ _).trans hR₀)
  obtain ⟨c', hc', H'⟩ := H' K hK ((le_max_right _ _).trans he₀) ((le_max_right _ _).trans hR₀)
  refine ⟨min c c', lt_min hc hc', fun {S e he R _ D D' j} hj hj1 hDD hKD hKD' hϱ {h₁ h₂} W W' hW V V' V₀ hV hV' hV₀ F F' F₀ hF hF' hF₀ β hβ hβc hij hjβ hnew hlow htop b hb ↦ ?_⟩
  have hΩ : ∀ i, D.Ω i ⊆ D'.Ω i := fun i ↦ by
    by_cases h : i = j + 1
    · rw [h]; exact hDD.Ω_subset
    · rw [hDD.Ω_eq_of_ne i h]
  have h2 := H' D D' hKD hKD' hΩ hϱ W W' hW (hV.mono (min_le_right _ _)) (hV'.mono (min_le_right _ _)) hF hF' hβ (hβc.trans (min_le_right _ _)) hj hij hjβ
  have hκβ : 0 ≤ min 1 (κ / C) * β := mul_nonneg (le_min zero_le_one (by positivity)) hβ
  refine (H (D'.truncate (j + 1)) D' (hKD'.truncate _) hKD' (D'.truncate_Ω_subset _) (W'.ofΩOneSubset (D'.truncate_Ω_subset _ _)) W' rfl
    (by rw [DomainSeq.Support.ofΩOneSubset_sites, hW]; exact hV₀.mono (min_le_left _ _)) (by rw [DomainSeq.Support.ofΩOneSubset_sites, hW]; exact hV'.mono (min_le_left _ _))
    (F₁ := F₀) (F₂ := F') (by rw [DomainSeq.Support.ofΩOneSubset_sites, hW]; exact hF₀) (by rw [DomainSeq.Support.ofΩOneSubset_sites, hW]; exact hF') hκβ
    ((mul_le_of_le_one_left hβ (min_le_left _ _)).trans (hβc.trans (min_le_left _ _))) ?_ (by omega) hj1 b
    (by rw [DomainSeq.truncate_Ω_of_le (by omega)]; exact hb)).trans ?_
  · rw [DomainSeq.Support.ofΩOneSubset_sites, hW]
    intro i hi b' hb' h1' h2'
    rcases lt_trichotomy i (j + 1) with him | rfl | him
    · rw [hlow i hi (by omega) b' hb' h1' h2', sub_self, norm_zero]; exact hκβ
    · rw [htop b' hb' h1' h2']
      by_cases h : b' ∈ S.bondsMeeting (j + 1) hi (D.Ω (j + 2))
      · exact h2 b' h
      · rw [hnew b' ?_ h1' h2', sub_self, norm_zero]
        · exact hκβ
        rw [D'.layerBonds_eq_sdiff, hDD.Ω_eq_of_ne (j + 1 + 1) (by omega)]
        refine mem_sdiff.2 ⟨Scales.mem_bondsMeeting.2 ?_, h⟩
        have := ((D'.truncate (j + 1)).mem_layerBonds.1 hb').1
        rwa [DomainSeq.truncate_Ω_of_le le_rfl] at this
    · have := ((D'.truncate (j + 1)).mem_layerBonds.1 hb').1
      rw [DomainSeq.truncate_Ω_of_lt him] at this
      exact absurd this (by simp)
  · calc C * (min 1 (κ / C) * β) ≤ C * (κ / C * β) := by gcongr; exact min_le_right _ _
      _ = κ * β := by rw [← mul_assoc, mul_div_cancel₀ _ hC0.ne']

end MinimiserConstants

end CoreLean.WilsonLoop

end
