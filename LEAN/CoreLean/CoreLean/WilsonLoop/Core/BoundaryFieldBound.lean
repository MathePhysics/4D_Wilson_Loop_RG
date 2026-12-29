module

public import CoreLean.WilsonLoop.Core.BoundaryFieldSame
public import CoreLean.WilsonLoop.Core.DensityMargin
public import CoreLean.WilsonLoop.Core.HistoryBareField
public import CoreLean.WilsonLoop.Core.SupportRestriction

/-!
# The boundary fields of a label at its background are small

Core, `lem:localised-background` and `lem:chain-boundary-fields`(i), for the background of a label and all the boundary fields of its formation: at a bond of `𝖲_i` the boundary field
`h_i = (1/i) log(M^{i-1}(U)(b) V^{(i-1)}_𝖸(b)⁻¹)` of the minimiser `U` of the label lies in `𝔤`, and it is at most a multiple of `ε e^{-δ M₂ R_i}`, if the data are regular with the
constant `ε` on a support `W`, and the datum of the layer `0` near the set `𝖸` of the first step.

The set `𝖸` of a later step lies in `Ω_1`; that of the first step can reach beyond `W`. The minimiser on `W`, continued by the datum, is the minimiser on the union of `W` and this set
(`lem:support`), so that all the steps are compared on one support.

## Main statements

* `Label.Formation.isUnion_stepSets_one`, `Label.isRegularData_union_stepSets`: the union of a support and the set of the first step, and the data on it.
* `MinimiserConstants.IsBoundaryFieldConstants`, `MinimiserConstants.exists_isBoundaryFieldConstants`: the bound of all the boundary fields.

## References

* Core, `lem:support`, `def:boundary-field`, `lem:localised-background`, `lem:chain-boundary-fields`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable {C : CubeSystem}

omit [CompactSpace G.carrier] in
/-- The set `𝖸` of the first step is a union of cubes of every grid whose cubes divide those of the grids of the label. -/
theorem Formation.isUnion_stepSets_one {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {e : ℕ} (he : e ≤ C.eM) (hg : e ≤ C.mT + C.k) : (C.grid e hg).IsUnion (f.stepSets 1) := by
  induction f with
  | zero => exact CubeGrid.isUnion_empty
  | @step n ℓ f hk σ hLR ih =>
    by_cases h : 1 = n + 1
    · obtain rfl : n = 0 := by omega
      have e1 : (f.step hk σ hLR).stepSets 1 = (ℓ.step σ hLR).boundaryRegion 0 := Function.update_self ..
      have hdvd : ∀ j (hj : j ≤ 1), (C.grid e hg).side ∣ (C.pi j (hj.trans hk)).side := fun j hj => Scales.grid_side_dvd _ _ (by omega)
      rw [e1, Label.boundaryRegion_step_eq_outerRegion_sdiff]
      exact ((ℓ.step σ hLR).isUnion_outerRegion (Nat.zero_le _) (hdvd 0 (Nat.zero_le _)) fun _ h1 => (hdvd 1 le_rfl).trans (C.pi_side_dvd_r h1)).sdiff
        (((ℓ.step σ hLR).isUnion_Λ 1 le_rfl).of_dvd (hdvd 1 le_rfl))
    · have e1 : (f.step hk σ hLR).stepSets 1 = f.stepSets 1 := Function.update_of_ne h ..
      rw [e1]
      exact ih
  | @operation n ℓ f ρ hLR ih => exact ih

/-- **The data on the union of a support `W` and the set `𝖸` of the first step** (Core, `lem:old-tests`(i), `prop:history-regular`): they are regular there with the constant `ε`, if they are on `W`
and the plaquettes of the datum of the layer `0` which touch the set and have no corner in `Ω_1` are at most `ε`. -/
theorem isRegularData_union_stepSets {r : ℝ} {hr : G.IsLogRadius r} {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {W : Finset (Site C.size)} (hW : ∀ x y, y ∈ ℓ.Ω 1 → dinf x y ≤ C.L → x ∈ W)
    {V : Data G C.toScales} {ε : ℝ} (hV : IsRegularData hr ℓ.toDomainSeq W V ε)
    (hbare : ∀ p : Site (C.cellNum 0) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → (∃ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∈ f.stepSets 1) →
      (∀ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∉ ℓ.Ω 1) → (plaqDev (V 0) p : ℝ) ≤ ε) :
    IsRegularData hr ℓ.toDomainSeq (W ∪ f.stepSets 1) V ε := by
  intro j hj p hp hpW
  by_cases hall : DomainSeq.plaqCornerSites j hj p ⊆ W
  · exact hV j hj p hp hall
  obtain ⟨y, hy, hyW⟩ := not_subset.1 hall
  obtain ⟨hp0, ⟨x₀, hx₀, hx₀Ω⟩, hp1⟩ := ℓ.toDomainSeq.mem_layerPlaquettes.1 hp
  rcases j with _ | j
  · exact hbare p (ne_of_lt hp0) ⟨y, hy, (mem_union.1 (hpW hy)).resolve_left hyW⟩ hp1
  exfalso
  have hjn : j + 1 ≤ n := not_lt.1 fun hj' => by
    have h1 : x₀ ∈ ℓ.Ω (j + 1) := hx₀Ω
    rw [ℓ.Ω_of_lt (j + 1) hj'] at h1
    exact notMem_empty _ h1
  have hdist : dinf y x₀ ≤ C.L ^ (j + 1) := by
    have hex : ∀ z ∈ DomainSeq.plaqCornerSites (j + 1) hj p, ∃ u, z = (C.cells (j + 1) hj).centre u := fun z hz => by
      simp only [DomainSeq.plaqCornerSites, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨u, rfl⟩ := hex y hy
    obtain ⟨v, rfl⟩ := hex x₀ hx₀
    have h1 := DomainSeq.touch_of_mem_plaqCornerSites (ne_of_lt hp0) hy hx₀
    exact (Scales.dinf_centre_cells hj u v).trans_le ((Nat.mul_le_mul_left _ h1).trans_eq (mul_one _))
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact hyW (hW y x₀ hx₀Ω (hdist.trans_eq (by rw [zero_add, pow_one])))
  · have hLM : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
    have h1 : y ∈ ℓ.Ω j := ℓ.mem_Ω_of_dinf_le hjn hx₀Ω (hdist.trans (by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_right _ (hLM.trans (Nat.le_mul_of_pos_left _ (by norm_num)))))
    exact hyW (hW y y (ℓ.toDomainSeq.Ω_anti hj0 h1) (by rw [dinf_self]; exact Nat.zero_le _))

end Label

namespace MinimiserConstants

variable [NeZero N] {r : ℝ} {L : ℕ}

/-- **The numbers of the bound of the boundary fields**: for a formation of a label of an order `n ≥ 1`, data which are regular with a constant `ε ≤ c` on a support `W` and near the set `𝖸` of the first
step, and the minimiser `F` of the label for the data in the axial gauge, the boundary field `h_i(b)`, `b ∈ 𝖲_i`, of `F` lies in `𝔤` and is at most `C_h ε e^{-δ M₂ R_i}`. -/
def IsBoundaryFieldConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (c Ch δ : ℝ) : Prop :=
  0 < c ∧ 0 < Ch ∧ 0 < δ ∧ ∀ {C : CubeSystem}, C.L = L → ∀ (heMc : eMc ≤ C.mT) (P : BoundaryParams C G), P.toCubeTestParams = K.cubeTestParams hr hG C eMc heMc →
    P.𝔱 = TransportRule.mean C.toScales P.hr P.hG → (C.L + 9) * C.M₂ ≤ C.M → (∀ i, 1 ≤ i → i ≤ C.k → 50 ≤ C.R i) →
    ∀ {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : ℓ.toDomainSeq.Support K.eM₁ heM₁ K.R₂) {V : Data G C.toScales} {ε : ℝ}, 0 ≤ ε → ε ≤ c →
    IsRegularData P.hr ℓ.toDomainSeq W.sites V ε →
    (∀ p : Site (C.cellNum 0) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → (∃ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∈ f.stepSets 1) →
      (∀ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∉ ℓ.Ω 1) → (plaqDev (V 0) p : ℝ) ≤ ε) →
    ∀ F : GField G C.size, F = (axialMinimiser P.hr ℓ.toDomainSeq W.sites P.hG P.𝔱 P.a₀v P.a₁v V).extend V.background →
    ∀ (i : ℕ) (μ : Fin 4) (x : Site C.size), (μ, x) ∈ f.boundaryBonds i →
      f.boundaryFields P F i μ x ∈ G.lie ∧ ‖f.boundaryFields P F i μ x‖ ≤ Ch * (Real.exp (-(δ * (C.M₂ * C.R i))) * ε) ∧
      ∀ (m : ℕ) (hm : m + 1 ≤ C.k), i = m + 1 →
        ‖(((fieldAverage C.toScales P.hr m (Nat.le_of_succ_le hm) F μ ((C.cells m (Nat.le_of_succ_le hm)).cubeOf x) * (f.localFields P F i μ x)⁻¹ : G.carrier) :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1

/-- **The boundary fields of a label at its background are small** (Core, `lem:localised-background`, `lem:chain-boundary-fields`(i)): for the numbers `K` of `thm:minimiser` with `M₁`, `R₂` large
and a block size `M_c` large for `K` there are numbers as in `IsBoundaryFieldConstants`. The label at the step which formed the index `i` has smaller domains than the final label, and the
minimiser of the final label is compared with the localised minimiser of that step (`exists_localisedField_close_of_subset`). -/
theorem exists_isBoundaryFieldConstants [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ →
      ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c Ch δ : ℝ, K.IsBoundaryFieldConstants hr hG eMc c Ch δ := by
  obtain ⟨e₀, R₀, H₀⟩ := exists_localisedField_close_of_subset (N := N) hr hG L
  refine ⟨e₀, R₀, fun K hK hKe hKR => ?_⟩
  obtain ⟨eMc₀, H₁⟩ := H₀ K hK hKe hKR
  refine ⟨max eMc₀ (K.eM₁ + K.R₂ + 3), fun eMc heMc₀ => ?_⟩
  obtain ⟨c, C₁, δ, hc, hC₁, hδ, H₂⟩ := H₁ eMc ((le_max_left _ _).trans heMc₀)
  have hKeM : K.eM₁ + K.R₂ + 3 ≤ eMc := (le_max_right _ _).trans heMc₀
  refine ⟨min (min c (min r (1 / 2) / C₁)) K.a₁v, 2 * C₁, 2 * δ, lt_min (lt_min hc (div_pos (lt_min hr.pos one_half_pos) hC₁)) K.a₁v_pos, by positivity, by positivity, ?_⟩
  intro C hCL heMc P hP hPt hM₂ hR50 n ℓ f heM₁ W₁ V ε hε hεc hV hbare F hF
  subst hCL
  have hεc₁ : ε ≤ c := hεc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεr' : C₁ * ε ≤ min r (1 / 2) := by
    rw [mul_comm]
    exact (le_div_iff₀ hC₁).1 (hεc.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεr : C₁ * ε ≤ r := hεr'.trans (min_le_left _ _)
  have hεa : ε ≤ K.a₁v := hεc.trans (min_le_right _ _)
  have hPr : P.r = r := congrArg CubeTestParams.r hP
  have hPe : P.eMc = eMc := congrArg CubeTestParams.eMc hP
  have hPa₁ : P.a₁v = K.a₁v := congrArg CubeTestParams.a₁v hP
  have hPc := P.eMc_add_two_le
  have h3L := C.three_le_L
  have hLp : 0 < C.L := C.L_pos
  have hple : ∀ {a b : ℕ}, a ≤ b → C.L ^ a ≤ C.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  have hKR₂ := K.twentyOne_mul_le_R₂
  -- the two supports
  have hMc : K.R₂ * C.L ^ K.eM₁ ≤ C.M := by
    calc K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ K.R₂ * C.L ^ K.eM₁ := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = C.L ^ (K.R₂ + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hTen : 10 * C.L ^ K.eM₁ < C.L ^ C.mT := by
    have h27 : 3 ^ 3 ≤ C.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * C.L ^ K.eM₁ < C.L ^ 3 * C.L ^ K.eM₁ := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = C.L ^ (3 + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have heM : K.eM₁ ≤ C.eM := by omega
  have hnear : ∀ x y, y ∈ ℓ.Ω 1 → dinf x y ≤ 8 * C.L → x ∈ W₁.sites := fun x y hy h => W₁.mem_of_dinf_le x y hy (h.trans
    (Nat.mul_le_mul_right _ ((by omega : 8 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _)))))
  let W₂ : ℓ.toDomainSeq.Support K.eM₁ heM₁ K.R₂ :=
    { sites := W₁.sites ∪ f.stepSets 1
      isUnion := W₁.isUnion.union (f.isUnion_stepSets_one heM heM₁)
      mem_of_dinf_le := fun x y hy h => mem_union_left _ (W₁.mem_of_dinf_le x y hy h) }
  have hO : ∀ W : ℓ.toDomainSeq.Support K.eM₁ heM₁ K.R₂, MinimalOrbit P.hr ℓ.toDomainSeq W.sites P.hG P.a₀v P.a₁v K.B₃ := fun W => by
    have h : ∀ T : CubeTestParams C G, T = K.cubeTestParams hr hG C eMc heMc → MinimalOrbit T.hr ℓ.toDomainSeq W.sites T.hG T.a₀v T.a₁v K.B₃ := by
      rintro _ rfl
      exact hK ℓ.toDomainSeq ⟨rfl, heM, hMc.trans (Nat.le_mul_of_pos_left _ (by norm_num)), hTen⟩ heM₁ W
    exact h _ hP
  have hV₂ : IsRegularData P.hr ℓ.toDomainSeq W₂.sites V ε := Label.isRegularData_union_stepSets f (fun x y hy h => hnear x y hy (h.trans (Nat.le_mul_of_pos_left _ (by norm_num)))) hV hbare
  have hF₂ : F = (axialMinimiser P.hr ℓ.toDomainSeq W₂.sites P.hG P.𝔱 P.a₀v P.a₁v V).extend V.background := hF.trans
    (DomainSeq.extend_axialMinimiser_eq (W₁ := W₁.sites) (W₂ := W₂.sites) C.two_mul_L_le_mul_pow_eM subset_union_left hnear
      (hO W₁) (hO W₂) (hPa₁ ▸ K.a₁v_pos.le) (hV₂.mono (hPa₁ ▸ hεa)))
  -- the bound for the formations with smaller domains
  suffices key : ∀ {m : ℕ} {ℓ' : Label C m} (f' : ℓ'.Formation), (∀ j, ℓ'.Ω j ⊆ ℓ.Ω j) → (∀ j, f'.stepSets j ⊆ W₂.sites) →
      ∀ (i : ℕ) (μ : Fin 4) (x : Site C.size), (μ, x) ∈ f'.boundaryBonds i →
        f'.boundaryFields P F i μ x ∈ G.lie ∧ ‖f'.boundaryFields P F i μ x‖ ≤ 2 * C₁ * (Real.exp (-(2 * δ * (C.M₂ * C.R i))) * ε) ∧
        ∀ (m₁ : ℕ) (hm₁ : m₁ + 1 ≤ C.k), i = m₁ + 1 →
          ‖(((fieldAverage C.toScales P.hr m₁ (Nat.le_of_succ_le hm₁) F μ ((C.cells m₁ (Nat.le_of_succ_le hm₁)).cubeOf x) * (f'.localFields P F i μ x)⁻¹ : G.carrier) :
            (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 from
    key f (fun _ => Subset.rfl) fun j => by
      rcases Nat.lt_or_ge j 2 with hj | hj
      · interval_cases j
        · rw [f.stepSets_zero]; exact empty_subset _
        · exact subset_union_right
      · exact (f.stepSets_subset_Ω_one hj).trans W₂.Ω_one_subset
  intro m ℓ' f'
  induction f' with
  | zero => exact fun _ _ i μ x hx => absurd hx (Set.notMem_empty _)
  | @operation m ℓ' f' ρ hLR ih =>
    intro hΩ hY i μ x hx
    rw [Label.Formation.boundaryFields_operation f' ρ hLR F i μ hx.2]
    exact ih (fun j => (ℓ'.Ω_subset_rLabel_Ω ρ hLR j).trans (hΩ j)) hY i μ x hx.1
  | @step m ℓ' f' hk σ hLR ih =>
    intro hΩ hY i μ x hx
    by_cases hi : i = m + 1
    swap
    · rw [Label.Formation.boundaryBonds_step_of_ne f' hk σ hLR hi] at hx
      have e2 : (f'.step hk σ hLR).localFields P F i = f'.localFields P F i := Function.update_of_ne hi ..
      rw [Label.Formation.boundaryFields_step_of_ne f' hk σ hLR F hi, e2]
      refine ih (fun j => (ℓ'.Ω_subset_step_Ω σ hLR j).trans (hΩ j)) (fun j => ?_) i μ x hx
      by_cases hj : j = m + 1
      · rw [f'.stepSets_of_lt (by omega)]; exact empty_subset _
      · have e1 : (f'.step hk σ hLR).stepSets j = f'.stepSets j := Function.update_of_ne hj ..
        exact e1 ▸ hY j
    subst hi
    -- the set `𝖸` of the step
    have hYW : (ℓ'.step σ hLR).boundaryRegion m ⊆ W₂.sites := by
      have e1 : (f'.step hk σ hLR).stepSets (m + 1) = (ℓ'.step σ hLR).boundaryRegion m := Function.update_self ..
      exact e1 ▸ hY (m + 1)
    have hYu : ∀ hg : eMc + 1 ≤ C.mT + C.k, (C.grid (eMc + 1) hg).IsUnion ((ℓ'.step σ hLR).boundaryRegion m) := fun hg => by
      have hdvd : ∀ j (hj : j ≤ m + 1), (C.grid (eMc + 1) hg).side ∣ (C.pi j (hj.trans hk)).side := fun j hj => Scales.grid_side_dvd _ _ (by omega)
      rw [Label.boundaryRegion_step_eq_outerRegion_sdiff]
      exact ((ℓ'.step σ hLR).isUnion_outerRegion m.le_succ (hdvd m m.le_succ) fun _ h1 =>
        (hdvd 1 (by omega)).trans (C.pi_side_dvd_r h1)).sdiff (((ℓ'.step σ hLR).isUnion_Λ (m + 1) le_rfl).of_dvd (hdvd (m + 1) le_rfl))
    obtain ⟨hax, -, -, h3⟩ := H₂ (S := C.toScales) rfl ℓ.toDomainSeq (ℓ'.step σ hLR).toDomainSeq hΩ P.toBoundaryNumbers hPr hPe hPt
      (congrArg CubeTestParams.M₁ hP) (congrArg CubeTestParams.a₀v hP) hPa₁ W₂ hk
      ((disjoint_empty_right _).mono_right ((ℓ'.step σ hLR).Ω_of_lt (m + 2) (by omega)).le) hYu
      (((ℓ'.step σ hLR).boundaryRegion_subset m).trans ((ℓ'.step σ hLR).Λ_subset_Ω m)) hYW
      (fun x x' hx hx' hd => Label.mem_step_Ω_iff_of_dinf_le P hx hx' hd) hε hεc₁ hV₂ F hF₂
    -- the bond
    obtain ⟨m', hm', him, -, hval⟩ := (f'.step hk σ hLR).boundaryFields_eq_of_isAxialGauge (P := P) (F := F) (hax.mono hΩ) hx
    obtain rfl : m = m' := Nat.succ_injective him
    rw [Label.Formation.boundaryBonds_step_self, Label.boundaryBonds_of_one_le _ (Nat.succ_pos m) hk] at hx
    obtain ⟨b, hb, hbx⟩ : ∃ b ∈ C.bondsMeeting m hk.le ((ℓ'.step σ hLR).enlargedS (m + 1) hk), C.fineBond m hk.le b = (μ, x) := hx.2
    have e1 : b.1 = μ := congrArg Prod.fst hbx
    have e2 : (C.cells m hk.le).centre b.2 = x := congrArg Prod.snd hbx
    have hcen : (C.cells m hk.le).cubeOf x = b.2 := by rw [← e2]; exact CubeGrid.cubeOf_centre (g := C.cells m hk.le) b.2
    rw [hval, Label.Formation.localFields, Function.update_self, hcen, ← e1]
    clear hval hbx
    -- the distance of the bond from the complement of `𝖸`
    have hdist : ∀ z ∉ (ℓ'.step σ hLR).boundaryRegion m,
        (2 * (C.M₂ * C.R (m + 1)) + (2 * C.L ^ (eMc + 2) + 5)) * C.L ^ (m + 1) ≤ dinf ((C.cells m hk.le).centre b.2) z := fun z hz => by
      have hstep : dinf ((C.cells m hk.le).centre b.2) ((C.cells m hk.le).centre (b.2 + unit _ b.1)) ≤ C.L ^ m :=
        (dinf_centre_add_unit_le (C.cells m hk.le) b.2 b.1).trans_eq (C.cells_side m hk.le)
      have hLn : C.L ^ m ≤ C.L ^ (m + 1) := hple m.le_succ
      have h1 : (C.r (m + 1) hk).side ≤ dinf ((C.cells m hk.le).centre b.2) z + 3 * (C.m (m + 1) hk).side + C.L ^ (m + 1) := by
        obtain ⟨q', hq', hqq⟩ : ∃ q', q' ∈ (ℓ'.step σ hLR).enlargedS (m + 1) hk ∧ dinf q' ((C.cells m hk.le).centre b.2) ≤ C.L ^ m := by
          rcases Scales.mem_bondsMeeting.1 hb with h | h
          · exact ⟨_, h, by rw [dinf_self]; exact Nat.zero_le _⟩
          · exact ⟨_, h, by rw [dinf_comm]; exact hstep⟩
        have h4 := Label.side_le_dinf_add_of_mem_enlargedS σ hLR hq' hz
        have h5 := dinf_triangle q' ((C.cells m hk.le).centre b.2) z
        omega
      have hnum : 5 * (C.M₂ * C.R (m + 1)) + 2 * C.L ^ (eMc + 2) + 6 ≤ C.M * C.R (m + 1) := by
        have e1 : 12 * (C.M₂ * C.R (m + 1)) ≤ C.M * C.R (m + 1) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (by omega)).trans hM₂)
        have e2 : 50 * C.L ^ (eMc + 2) ≤ C.M * C.R (m + 1) := by
          rw [mul_comm]
          exact Nat.mul_le_mul (hple (by omega)) (hR50 (m + 1) (Nat.succ_pos m) hk)
        have e3 : 0 < C.L ^ (eMc + 2) := pow_pos hLp _
        omega
      rw [C.r_side (j := m + 1) hk, C.m_side (j := m + 1) hk] at h1
      have h4 := Nat.mul_le_mul_right (C.L ^ (m + 1)) hnum
      have e4 : (5 * (C.M₂ * C.R (m + 1)) + 2 * C.L ^ (eMc + 2) + 6) * C.L ^ (m + 1) =
          (2 * (C.M₂ * C.R (m + 1)) + (2 * C.L ^ (eMc + 2) + 5)) * C.L ^ (m + 1) + 3 * (C.M₂ * C.R (m + 1) * C.L ^ (m + 1)) + C.L ^ (m + 1) := by ring
      omega
    obtain ⟨h4, -⟩ := h3 b (2 * ((C.M₂ : ℝ) * C.R (m + 1))) (by positivity) fun z hz => by
      have := hdist z hz
      exact_mod_cast this
    -- the value
    set A := fieldAverage C.toScales P.hr m hk.le F with hA
    set B := (ℓ'.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ'.step σ hLR).boundaryRegion m) m hk (fieldAverage C.toScales P.hr (m + 1) hk F) A with hB
    have h5 : ‖(((A b.1 b.2 * (B b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        C₁ * (Real.exp (-(2 * δ * (C.M₂ * C.R (m + 1)))) * ε) := by
      have h6 := bondDeviation_comm A B b
      rw [bondDeviation, bondDeviation, ENNReal.coe_inj] at h6
      refine (congrArg NNReal.toReal h6).trans_le (h4.trans_eq ?_)
      congr 4
      ring
    have h6 : Real.exp (-(2 * δ * (C.M₂ * C.R (m + 1)))) * ε ≤ ε :=
      mul_le_of_le_one_left hε (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    have h7 := h5.trans ((mul_le_mul_of_nonneg_left h6 hC₁.le).trans hεr)
    rw [boundaryValue_one_one, show (-Complex.I : ℂ) = 1 / Complex.I by simp]
    refine ⟨hr.smul_logM_mem_lie (mul_mem (A b.1 b.2).2 (inv_mem (B b.1 b.2).2)) h7, (hr.norm_smul_logM_le (mul_mem (A b.1 b.2).2 (inv_mem (B b.1 b.2).2)) h7).trans ?_, fun m₁ hm₁ e => ?_⟩
    swap
    · obtain rfl : m = m₁ := Nat.succ_injective e
      rw [hcen]
      exact (h5.trans ((mul_le_mul_of_nonneg_left h6 hC₁.le).trans (hεr'.trans (min_le_right _ _)))).trans_lt one_half_lt_one
    have h8 : 0 ≤ C₁ * (Real.exp (-(2 * δ * (C.M₂ * C.R (m + 1)))) * ε) := by positivity
    have h9 := mul_le_mul (by linarith only [Real.pi_lt_four] : Real.pi / 2 ≤ 2) h5 (norm_nonneg _) zero_le_two
    exact h9.trans_eq (by ring)

end MinimiserConstants

end WilsonLoop

end CoreLean

end
