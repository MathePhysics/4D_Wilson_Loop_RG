module

public import CoreLean.WilsonLoop.Core.BoundaryField
public import CoreLean.WilsonLoop.Core.LayerDeviation

/-!
# The data of a minimiser on a support which crosses the boundary of the top domain

Core, `lem:localised-background` (the data of `U_Y`, and "The function `B` without the second property"), and `def:component-weight`(iii).  On a bond of a layer
`i ≤ n` with one end in `Ω_{n+1}` and one outside, the value `M^i(Q^{s*}_{n+1}V_{n+1})(c)` of the mixed data is multiplied by the mean transport of `V_n` in the
block of order `n + 1` of the end outside `Ω_{n+1}`.  The averages of a regular field in the axial gauge are near these data at every bond.

The axial gauge does not make the factor trivial: outside `Ω_{n+1}` the chains of the blocks end at the order `n`, and the factor is the step from `n` to `n + 1`.
For the proof the field is transformed by these steps; the transformed field is in the axial gauge up to the order `n + 1` on both sides of the boundary.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The sequence of domains all of which up to the order `m` are the whole lattice. -/
def Scales.fullSeq (S : Scales) (e : ℕ) (he : e ≤ S.mT) {m : ℕ} (hm : m ≤ S.k) : DomainSeq S e he 1 where
  Ω j := if j ≤ m then Finset.univ else ∅
  Ω_zero := by simp only [Nat.zero_le, if_true]
  Ω_succ_subset j := by
    split_ifs with h h' h'
    · exact subset_rfl
    · omega
    · exact Finset.empty_subset _
    · exact subset_rfl
  Ω_eq_empty j hj := ite_eq_right (by omega)
  isUnion j _ := by
    split_ifs
    · exact CubeGrid.isUnion_univ
    · exact CubeGrid.isUnion_empty
  sep j _ _ x hx y hy := by
    split_ifs at hx hy with h h'
    · exact absurd hx (by simp only [Finset.compl_univ, Finset.notMem_empty, not_false_eq_true])
    · exact absurd hy (Finset.notMem_empty y)
    · omega
    · exact absurd hy (Finset.notMem_empty y)

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The factor of the data at an end `z` of a bond**: outside `Ω` the transport of `V_n` from the centre of the block of order `n + 1` of `z` to the block of
order `n` of `z`, and `1` in `Ω`. -/
def outerTransport {S : Scales} (𝔱 : TransportRule G S) (Ω : Finset (Site S.size)) (n : ℕ) (hn : n + 1 ≤ S.k) (Vn : GField G (S.cellNum n)) (z : Site S.size) :
    G.carrier :=
  if z ∈ Ω then 1 else 𝔱.transport n hn Vn ((S.cells n (Nat.le_of_succ_le hn)).cubeOf z)

/-- **The data of `lem:localised-background` with the factor of the bonds which leave `Ω`**: at a bond which meets `Ω` the value of the mixed data is
conjugated by the factors of its two ends, one of which is `1`. -/
def transportedData (S : Scales) (hr : G.IsLogRadius r) (𝔱 : TransportRule G S) (Ω : Finset (Site S.size)) (n : ℕ) (hn : n + 1 ≤ S.k)
    (V' : GField G (S.cellNum (n + 1))) (Vn : GField G (S.cellNum n)) : Data G S := fun i μ y =>
  if h : ∃ hi : i ≤ S.k, (μ, y) ∈ S.bondsMeeting i hi Ω then
    (outerTransport 𝔱 Ω n hn Vn ((S.cells i h.choose).centre y))⁻¹ * mixedData S hr Ω n hn V' Vn i μ y *
      outerTransport 𝔱 Ω n hn Vn ((S.cells i h.choose).centre (y + unit _ μ))
  else mixedData S hr Ω n hn V' Vn i μ y

section Values

variable {S : Scales} {hr : G.IsLogRadius r} {𝔱 : TransportRule G S} {Ω : Finset (Site S.size)} {n : ℕ} {hn : n + 1 ≤ S.k}
  {V' : GField G (S.cellNum (n + 1))} {Vn : GField G (S.cellNum n)}

theorem transportedData_of_mem {i : ℕ} (hi : i ≤ S.k) {μ : Fin 4} {y : Site (S.cellNum i)} (h : (μ, y) ∈ S.bondsMeeting i hi Ω) :
    transportedData S hr 𝔱 Ω n hn V' Vn i μ y = (outerTransport 𝔱 Ω n hn Vn ((S.cells i hi).centre y))⁻¹ * mixedData S hr Ω n hn V' Vn i μ y *
      outerTransport 𝔱 Ω n hn Vn ((S.cells i hi).centre (y + unit _ μ)) :=
  dite_eq_left (⟨hi, h⟩ : ∃ hi : i ≤ S.k, (μ, y) ∈ S.bondsMeeting i hi Ω)

theorem transportedData_of_notMem {i : ℕ} (hi : i ≤ S.k) {μ : Fin 4} {y : Site (S.cellNum i)} (h : (μ, y) ∉ S.bondsMeeting i hi Ω) :
    transportedData S hr 𝔱 Ω n hn V' Vn i μ y = mixedData S hr Ω n hn V' Vn i μ y :=
  dite_eq_right fun h' => h h'.choose_spec

/-- At a bond which does not leave `Ω` the data are the mixed data. -/
theorem transportedData_eq_mixedData {i : ℕ} (hi : i ≤ S.k) {μ : Fin 4} {y : Site (S.cellNum i)}
    (h : (S.cells i hi).centre y ∈ Ω ↔ (S.cells i hi).centre (y + unit _ μ) ∈ Ω) :
    transportedData S hr 𝔱 Ω n hn V' Vn i μ y = mixedData S hr Ω n hn V' Vn i μ y := by
  by_cases hm : (μ, y) ∈ S.bondsMeeting i hi Ω
  · have h1 : (S.cells i hi).centre y ∈ Ω := (Scales.mem_bondsMeeting.1 hm).elim id h.2
    rw [transportedData_of_mem hi hm, outerTransport, outerTransport, ite_eq_left h1, ite_eq_left (h.1 h1), inv_one, one_mul, mul_one]
  · exact transportedData_of_notMem hi hm

/-- The factor is `1` at the centre of a block of order `n + 1`. -/
theorem outerTransport_centre (c : (S.cells (n + 1) hn).Idx) : outerTransport 𝔱 Ω n hn Vn ((S.cells (n + 1) hn).centre c) = 1 := by
  unfold outerTransport
  split_ifs
  · rfl
  · exact 𝔱.transport_of_blockCentre_eq _ _ _ _ (Scales.blockCentre_cubeOf_centre _ hn n.lt_succ_self c)

/-- At a bond of `T^{(n+1)}` which meets `Ω` the datum is the value of `V_{n+1}`. -/
theorem transportedData_succ {μ : Fin 4} {y : Site (S.cellNum (n + 1))} (h : (μ, y) ∈ S.bondsMeeting (n + 1) hn Ω) :
    transportedData S hr 𝔱 Ω n hn V' Vn (n + 1) μ y = V' μ y := by
  rw [transportedData_of_mem hn h, mixedData_of_mem hn h, fieldAverage_straightExt_self]
  refine (congrArg₂ (fun p q : G.carrier => p⁻¹ * V' μ y * q) (outerTransport_centre y) (outerTransport_centre (y + unit _ μ))).trans ?_
  simp only [inv_one, one_mul, mul_one]

namespace DomainSeq

/-- **The minimiser for the data with the transport factor** (Core, `lem:localised-background`, `def:component-weight`(iii)): the minimal configuration of the
sequence localised to `Y`, on the support `Y` and in the axial gauge, made measurable as in `localisedMinimiser`. -/
def transportedMinimiser {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R) (Y : Finset (Site S.size)) (n : ℕ)
    (hn : n + 1 ≤ S.k) (V' : GField G (S.cellNum (n + 1))) (Vn : GField G (S.cellNum n)) : SupportField G Y :=
  measurableAxialMinimiser P.hr (D.boundarySeq P Y n hn) Y P.hG P.𝔱 P.a₀v P.a₁v (transportedData S P.hr P.𝔱 (D.Ω (n + 1)) n hn V' Vn)

theorem transportedMinimiser_eq_axialMinimiser [NeZero N] {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {P : BoundaryNumbers G S e R}
    {Y : Finset (Site S.size)} (hRM : 2 * S.L ≤ 27 * S.L ^ P.eMc)
    (hWL : (D.boundarySeq P Y n hn).ContainsLayerBlocks Y) (hW : (D.boundarySeq P Y n hn).ContainsΩOneBonds Y) {B₃ : ℝ}
    (hM : MinimalOrbit P.hr (D.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v) (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r S.L)
    (V' : GField G (S.cellNum (n + 1))) (Vn : GField G (S.cellNum n)) :
    D.transportedMinimiser P Y n hn V' Vn = axialMinimiser P.hr (D.boundarySeq P Y n hn) Y P.hG P.𝔱 P.a₀v P.a₁v
      (transportedData S P.hr P.𝔱 (D.Ω (n + 1)) n hn V' Vn) := by
  rw [transportedMinimiser, measurableAxialMinimiser_eq_of_le hRM hWL hW hM ha₁ ha₀ hc]

end DomainSeq

end Values

namespace DomainSeq

/-- **The averages of a field in the axial gauge are near the data with the transport factor** (Core, `lem:localised-background`(iv), "The function `B`
without the second property"), on a set `Z` as in `exists_norm_fieldAverage_sub_mixedData_le_near`: at every bond of `T^{(i)}`, `i ≤ n`, with both ends in
`Ω_n ∩ Z`, the average `M^i(F)` is within `C L² a` of the data of `M^{n+1}(F)` and `M^n(F)`. The bound of the plaquettes is needed within the distance
`2 a_{n+1}` of the first end of the bond only (Core, `lem:localised-background`(v)). -/
theorem exists_norm_fieldAverage_sub_transportedData_le_near [NeZero N] (hG : G.LieInput) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ cs : ℝ, 0 < cs ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 2 ≤ e →
      ∀ (n : ℕ) (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ → ∀ {Z : Finset (Site S.size)},
      (∀ hg : 1 + (n + 1) ≤ S.mT + S.k, (S.grid (1 + (n + 1)) hg).IsUnion Z) → ∀ {F : GField G S.size},
      (∀ x ∈ Z, ∀ l < D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr F l x = 1) →
      ∀ {a : ℝ}, 0 ≤ a → (S.L : ℝ) ^ 2 * a ≤ cs →
      ∀ {i : ℕ} (hi : i ≤ n) (ν : Fin 4) (x : Site (S.cellNum i)),
        (S.cells i (by omega)).centre x ∈ D.Ω n ∩ Z → (S.cells i (by omega)).centre (x + unit _ ν) ∈ D.Ω n ∩ Z →
        (∀ j, n ≤ j → j ≤ n + 1 → ∀ y μ ρ, plaqCorners y μ ρ ⊆ D.Ω j ∩ Z → (∀ z ∈ plaqCorners y μ ρ, Blocks.dinf z ((S.cells i (by omega)).centre x) ≤ 2 * S.L ^ (n + 1)) →
          (plaqDev F (y, μ, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing j) ^ 2) →
        ‖((fieldAverage S hr i (by omega) F ν x : GLN) : Mat) -
            (transportedData S hr (TransportRule.mean S hr hG) (D.Ω (n + 1)) n hn (fieldAverage S hr (n + 1) hn F)
              (fieldAverage S hr n (Nat.le_of_succ_le hn) F) i ν x : GLN)‖ ≤ max 1 (4 * (59 * Real.sqrt N)) * ((S.L : ℝ) ^ 2 * a) := by
  obtain ⟨cs₁, hcs₁, H₁⟩ := exists_norm_fieldAverage_sub_mixedData_le_near (r := r) hG hr L
  obtain ⟨cs₂, hcs₂, H₂⟩ := exists_norm_fieldAverage_sub_straightExt_le (r := r) hG hr L
  refine ⟨min cs₁ cs₂, lt_min hcs₁ hcs₂, ?_⟩
  intro S hSL e he R _ D he2 n hn hΩ Z hZ F hax a ha hac i hi ν x hx hx' hP
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hik : i ≤ S.k := hi.trans hnk
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have haL : a ≤ (S.L : ℝ) ^ 2 * a := le_mul_of_one_le_left ha hL2
  have hA0 : 0 ≤ max 1 (4 * (59 * Real.sqrt N)) := zero_le_one.trans (le_max_left _ _)
  by_cases hm : (ν, x) ∈ S.bondsMeeting i hik (D.Ω (n + 1))
  swap
  · -- no end in `Ω_{n+1}`: the mixed data
    have h1 := fun h => hm (Scales.mem_bondsMeeting.2 (Or.inl h))
    have h2 := fun h => hm (Scales.mem_bondsMeeting.2 (Or.inr h))
    rw [transportedData_of_notMem hik hm]
    exact (H₁ hSL D (by omega) n hn hZ hax ha (haL.trans (hac.trans (min_le_left _ _))) hi ν x hx hx'
      ⟨fun h => absurd h h1, fun h => absurd h h2⟩ (by rw [hΩ]; exact Finset.notMem_empty _) (by rw [hΩ]; exact Finset.notMem_empty _)
      fun j _ h3 h4 => hP j h3 h4).trans (mul_le_mul_of_nonneg_left haL hA0)
  -- the transformation by the steps of the chains outside `Ω_{n+1}`
  set 𝔱 := TransportRule.mean S hr hG with h𝔱
  set h : Site S.size → G.carrier := outerTransport 𝔱 (D.Ω (n + 1)) n hn (fieldAverage S hr n hnk F) with hh
  have hin : ∀ z ∈ D.Ω (n + 1), h z = 1 := fun z hz => ite_eq_left hz
  have hout : ∀ z ∉ D.Ω (n + 1), h z = 𝔱.chainStep hr F n z := fun z hz => (ite_eq_right hz).trans (𝔱.chainStep_of_lt hr hn z).symm
  have hcen : ∀ c, h ((S.cells (n + 1) hn).centre c) = 1 := fun c => by
    by_cases hc : (S.cells (n + 1) hn).centre c ∈ D.Ω (n + 1)
    · exact hin _ hc
    · rw [hout _ hc]; exact 𝔱.chainStep_centre_of_lt hr F hn n.lt_succ_self c
  have hsc : ∀ w ∈ D.Ω n, w ∉ D.Ω (n + 1) → D.toDomSeq.sc w = n := fun w h1 h2 => (D.mem_sdiff_iff_eq_sc.1 (Finset.mem_sdiff.2 ⟨h1, h2⟩)).symm
  have hsc' : ∀ w ∈ D.Ω (n + 1), D.toDomSeq.sc w = n + 1 := fun w h1 =>
    (D.mem_sdiff_iff_eq_sc.1 (Finset.mem_sdiff.2 ⟨h1, by rw [hΩ]; exact Finset.notMem_empty w⟩)).symm
  have hcΩ : ∀ {l : ℕ} (hl : l ≤ n + 1) (w : Site S.size), w ∈ D.Ω (n + 1) ↔
      (S.cells l (hl.trans hn)).centre ((S.cells l (hl.trans hn)).cubeOf w) ∈ D.Ω (n + 1) := fun {l} hl w =>
    ((D.isUnion_cells hn).of_dvd (S.cells_side_dvd_cells (hl.trans hn) hn hl)).mem_iff_centre w
  -- it is in the axial gauge up to the order `n + 1`
  have hchain : ∀ w ∈ D.Ω n ∩ Z, ∀ l < n + 1, 𝔱.chainStep hr (F.gauge h) l w = 1 := fun w hw l hl => by
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.1 hw
    rw [𝔱.chainStep_gauge hr F h (n := l) (by omega)]
    by_cases hwΩ : w ∈ D.Ω (n + 1)
    · rw [hin _ ((hcΩ (l := l + 1) (by omega) w).1 hwΩ), hin _ ((hcΩ (l := l) (by omega) w).1 hwΩ), hax w hw2 l (by rw [hsc' w hwΩ]; exact hl),
        inv_one, one_mul, one_mul]
    · have h0 : h ((S.cells l (by omega)).centre ((S.cells l (by omega)).cubeOf w)) = 𝔱.chainStep hr F n w := by
        rw [hout _ (fun h' => hwΩ ((hcΩ (l := l) (by omega) w).2 h')), 𝔱.chainStep_centre_cubeOf_of_le hr F (by omega) (by omega) w]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h1 | rfl
      · rw [h0, hout _ (fun h' => hwΩ ((hcΩ (l := l + 1) (by omega) w).2 h')), 𝔱.chainStep_centre_cubeOf_of_le hr F (by omega) (by omega) w,
          hax w hw2 l (by rw [hsc w hw1 hwΩ]; exact h1), mul_one, mul_inv_cancel]
      · rw [h0, hcen, one_mul, mul_inv_cancel]
  -- the bond of the order `n + 1`
  have hU : (S.grid (1 + (n + 1)) (by omega)).IsUnion (D.Ω n ∩ Z) :=
    ((D.isUnion n hnk).of_dvd (Scales.grid_side_dvd _ _ (by omega))).inter (hZ (by omega))
  obtain ⟨b, hb, h1, h2⟩ := S.exists_bondCells_of_isUnion (hi.trans n.le_succ) hn (g := S.grid (1 + (n + 1)) (by omega))
    (Scales.grid_side_dvd _ _ (by omega)) (by
      show 3 ≤ S.L ^ (1 + (n + 1)) / S.L ^ (n + 1)
      rw [Nat.pow_div (by omega) S.L_pos, Nat.add_sub_cancel, pow_one]
      exact S.three_le_L) hU ν x hx hx'
  have key := H₂ hSL (S.fullSeq e he hn) (F := F.gauge h) (a := (S.L : ℝ) ^ 2 * a) (ha.trans haL) (hac.trans (min_le_right _ _)) hn b
    (fun w _ => ((S.fullSeq e he hn).mem_sdiff_iff_eq_sc.1 (Finset.mem_sdiff.2 ⟨by
      show w ∈ (if n + 1 ≤ n + 1 then Finset.univ else ∅)
      rw [if_pos le_rfl]; exact Finset.mem_univ w, by
      show w ∉ (if n + 1 + 1 ≤ n + 1 then Finset.univ else ∅)
      rw [if_neg (by omega)]; exact Finset.notMem_empty w⟩)).symm)
    (fun w hw => hchain w (hb hw))
    (fun w ν' σ' hw => by
      rw [plaqDev_gauge]
      refine (hP n le_rfl n.le_succ w ν' σ' (hw.trans hb) fun z hz => S.dinf_le_of_mem_bondCells (hw hz) h1).trans (le_of_eq ?_)
      rw [← S.spacing_zero_div_succ_sq_mul n]; ring)
    (fieldAverage S hr (n + 1) hn F) (by
      rw [fieldAverage_gauge]
      refine ((congrArg₂ (fun p q : G.carrier => p * fieldAverage S hr (n + 1) hn F b.1 b.2 * q⁻¹) (hcen b.2) (hcen (b.2 + unit _ b.1))).trans ?_).symm
      simp only [one_mul, inv_one, mul_one]) (Nat.lt_succ_of_le hi) ν x h1 h2
  rw [transportedData_of_mem hik hm, mixedData_of_mem hik hm]
  rw [fieldAverage_gauge] at key
  set M := fieldAverage S hr i hik (straightExt S (n + 1) hn (fieldAverage S hr (n + 1) hn F)) ν x with hM
  set V := fieldAverage S hr i hik F ν x with hV
  set u := h ((S.cells i hik).centre x) with hu
  set u' := h ((S.cells i hik).centre (x + unit _ ν)) with hu'
  have e : ((V : GLN) : Mat) - ((u⁻¹ * M * u' : G.carrier) : GLN) = ((u⁻¹ : G.carrier) : GLN) * ((((u * V * u'⁻¹ : G.carrier) : GLN) : Mat) - (M : GLN)) * (u' : GLN) := by
    rw [mul_sub, sub_mul]
    congr 1
    · norm_cast
      congr 2
      group
  rw [e, opNorm_unitary_mul _ _ _ (G.unitary _ (u⁻¹).2) (G.unitary _ u'.2)]
  exact key

/-- **The averages of a field in the axial gauge are near the data with the transport factor** (Core, `lem:localised-background`(iv), "The function `B`
without the second property"), on a set `Z`, with the bound of the plaquettes on the whole set, as in `exists_norm_fieldAverage_sub_mixedData_le_on`: at every bond of `T^{(i)}`, `i ≤ n`, with both ends in
`Ω_n ∩ Z`, the average `M^i(F)` is within `C L² a` of the data of `M^{n+1}(F)` and `M^n(F)`. -/
theorem exists_norm_fieldAverage_sub_transportedData_le [NeZero N] (hG : G.LieInput) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ cs : ℝ, 0 < cs ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 2 ≤ e →
      ∀ (n : ℕ) (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ → ∀ {Z : Finset (Site S.size)},
      (∀ hg : 1 + (n + 1) ≤ S.mT + S.k, (S.grid (1 + (n + 1)) hg).IsUnion Z) → ∀ {F : GField G S.size},
      (∀ x ∈ Z, ∀ l < D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr F l x = 1) →
      ∀ {a : ℝ}, 0 ≤ a → (S.L : ℝ) ^ 2 * a ≤ cs →
      (∀ j, n ≤ j → j ≤ n + 1 → ∀ x ν ρ, plaqCorners x ν ρ ⊆ D.Ω j ∩ Z → (plaqDev F (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing j) ^ 2) →
      ∀ {i : ℕ} (hi : i ≤ n) (ν : Fin 4) (x : Site (S.cellNum i)),
        (S.cells i (by omega)).centre x ∈ D.Ω n ∩ Z → (S.cells i (by omega)).centre (x + unit _ ν) ∈ D.Ω n ∩ Z →
        ‖((fieldAverage S hr i (by omega) F ν x : GLN) : Mat) -
            (transportedData S hr (TransportRule.mean S hr hG) (D.Ω (n + 1)) n hn (fieldAverage S hr (n + 1) hn F)
              (fieldAverage S hr n (Nat.le_of_succ_le hn) F) i ν x : GLN)‖ ≤ max 1 (4 * (59 * Real.sqrt N)) * ((S.L : ℝ) ^ 2 * a) := by
  obtain ⟨cs, hcs, H⟩ := exists_norm_fieldAverage_sub_transportedData_le_near (r := r) hG hr L
  exact ⟨cs, hcs, fun {S} hSL {e he R} _ D he2 n hn hΩ {Z} hZ {F} hax {a} ha hac hP {i} hi ν x hx hx' =>
    H hSL D he2 n hn hΩ hZ hax ha hac hi ν x hx hx' fun j h2 h3 y μ ρ hc _ => hP j h2 h3 y μ ρ hc⟩

end DomainSeq

end WilsonLoop

end CoreLean

end
