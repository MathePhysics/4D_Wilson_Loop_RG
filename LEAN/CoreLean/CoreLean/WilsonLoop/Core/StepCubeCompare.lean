module

public import CoreLean.WilsonLoop.Core.BoundaryFieldSame
public import CoreLean.WilsonLoop.Core.CubeStepTest
public import CoreLean.WilsonLoop.Core.LocalisedSequence

@[expose] public section

/-!
# The minimiser of a step and the minimisers of its cubes

Core, the proof of `lem:old-tests`(ii), (iii): the minimiser `U_{n+1}` of the data of a step is compared with the minimiser of a cube `□'` of `𝗌_{n+1}` near the cube.  In (ii) the cube lies near the
new region `Ω_{n+1}`, and the two fields are close by the tests of the cube; in (iii) `□'^{∼4}` lies in `Ω_{n+1}`, the averages of the order `n + 1` agree, and the difference is exponentially small.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks CubeGrid DomainSeq Cubes

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}

omit [CompactSpace G.carrier] in
/-- Conjugation by two elements near `1` changes an element of `G` little. -/
theorem norm_inv_mul_mul_carrier_sub_le (X Y Z : G.carrier) {s : ℝ} (hX : ‖((X : GLN) : Mat) - 1‖ ≤ s) (hY : ‖((Y : GLN) : Mat) - 1‖ ≤ s) :
    ‖(((X⁻¹ * Z * Y : G.carrier) : GLN) : Mat) - (Z : GLN)‖ ≤ 2 * s := by
  have uX : ((X⁻¹ : G.carrier) : GLN).val ∈ unitary Mat := G.unitary _ (X⁻¹).2
  have uZ : ((Z : G.carrier) : GLN).val ∈ unitary Mat := G.unitary _ Z.2
  have h1 : ((X⁻¹ : G.carrier) : GLN).val * ((X : GLN) : Mat) = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, OneMemClass.coe_one, Units.val_one]
  have h2 : (((X⁻¹ * Z * Y : G.carrier) : GLN) : Mat) - (Z : GLN) = ((X⁻¹ : G.carrier) : GLN).val * (((Z : GLN) : Mat) * (((Y : GLN) : Mat) - 1) - (((X : GLN) : Mat) - 1) * (Z : GLN)) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_one, one_mul, mul_sub, ← mul_assoc _ ((X : GLN) : Mat), h1, one_mul, ← mul_assoc]
    abel
  rw [h2, CStarRing.norm_mem_unitary_mul _ uX]
  refine (norm_sub_le _ _).trans ?_
  rw [CStarRing.norm_mem_unitary_mul _ uZ, CStarRing.norm_mul_mem_unitary _ uZ, two_mul]
  exact add_le_add hY hX

namespace MinimiserConstants

/-- **The averages of the minimiser of a step at the lower layers** (Core, `lem:localised-background`(iv), as the proof of `lem:old-tests` uses it): at a bond which meets `Ω_{n+1}` they are near the
data of `V_{n+1}`, and at the other bonds near those of `V_n`. -/
theorem exists_norm_fieldAverage_step_sub_le [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ cs Cs : ℝ, 0 < cs ∧ 0 < Cs ∧ ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG → ∀ {C : CubeSystem} {n : ℕ} {hk : n < C.k} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq C.toScales e he R}, K.Fits D → 2 ≤ e → D.Ω (n + 2) = ∅ → ∀ {h : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ h K.R₂) {Vd : Data G C.toScales} {ε : ℝ}, 0 ≤ ε → ε ≤ K.a₁v →
      K.B₃ * ε ≤ cs → IsRegularData hr D W.sites Vd ε → ∀ {F : GField G C.size},
      F = (axialMinimiser hr D W.sites hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v Vd).extend Vd.background → ∀ {Z : Finset (Site C.size)},
      (∀ hg : 1 + (n + 1) ≤ C.mT + C.k, (C.grid (1 + (n + 1)) hg).IsUnion Z) → (C.cells (n + 1) hk).IsUnion Z → Z ⊆ D.Ω n → Z ⊆ W.sites → ∀ {s : ℝ},
      (∀ z ∈ Z, z ∉ D.Ω (n + 1) → ‖(((TransportRule.mean C.toScales hr hG).transport n hk (Vd n) ((C.cells n hk.le).cubeOf z) : GLN) : Mat) - 1‖ ≤ s) → 0 ≤ s →
      ∀ i (hi : i ≤ n), ∀ b ∈ C.bondsWithin i (hi.trans hk.le) Z,
        (b ∈ C.bondsMeeting i (hi.trans hk.le) (D.Ω (n + 1)) →
          ‖((fieldAverage C.toScales hr i (hi.trans hk.le) F b.1 b.2 : GLN) : Mat) - (cubeData C hr (n + 1) hk (Vd (n + 1)) i b.1 b.2 : GLN)‖ ≤ Cs * (K.B₃ * ε) + 2 * s) ∧
        (b ∉ C.bondsMeeting i (hi.trans hk.le) (D.Ω (n + 1)) →
          ‖((fieldAverage C.toScales hr i (hi.trans hk.le) F b.1 b.2 : GLN) : Mat) - (cubeData C hr n hk.le (Vd n) i b.1 b.2 : GLN)‖ ≤ Cs * (K.B₃ * ε)) := by
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun {K} _ {C n hk e he R} _ {D} hD => absurd ⟨hD.L_eq ▸ C.three_le_L, hD.L_eq ▸ C.odd_L⟩ hL⟩
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (by exact_mod_cast (by omega : 0 < L)) 2
  obtain ⟨cs, hcs, H⟩ := DomainSeq.exists_norm_fieldAverage_sub_transportedData_le (N := N) hG hr L
  refine ⟨cs / (L : ℝ) ^ 2, max 1 (4 * (59 * Real.sqrt N)) * (L : ℝ) ^ 2, div_pos hcs hL0, mul_pos (lt_max_of_lt_left one_pos) hL0, ?_⟩
  intro K hK C n hk e he R _ D hD he2 hΩ h W Vd ε hε hε' hεs hV F hF Z hZ hZ1 hZΩ hZW s hs hs0 i hi b hb
  obtain rfl := hD.L_eq
  obtain ⟨-, hP, hA, hX⟩ := hK.field_spec hD W hε hε' hV hF
  have hik := hi.trans hk.le
  have hΩ1 := D.isUnion_cells hk
  have hΩn := (D.isUnion_cells hk.le)
  have hZn : (C.cells n hk.le).IsUnion Z := hZ1.of_dvd (C.cells_side_dvd_cells hk.le hk n.le_succ)
  have hdvd := C.cells_side_dvd_cells hik hk.le hi
  have hdvd1 := C.cells_side_dvd_cells hik hk (hi.trans n.le_succ)
  -- the averages of the orders `n` and `n + 1` on `Z`
  have hAn : ∀ (ν : Fin 4) (w : Site (C.cellNum n)), (C.cells n hk.le).centre w ∈ Z → (C.cells n hk.le).centre (w + unit _ ν) ∈ Z → (C.cells n hk.le).centre w ∉ D.Ω (n + 1) →
      (C.cells n hk.le).centre (w + unit _ ν) ∉ D.Ω (n + 1) → fieldAverage C.toScales hr n hk.le F ν w = Vd n ν w := fun ν w h1 h2 h3 h4 =>
    hA n hk.le (ν, w) (D.mem_layerBonds.2 ⟨Or.inl (hZΩ h1), h3, h4⟩) (hZW h1) (hZW h2)
  have hTr := H rfl D he2 n hk hΩ hZ (F := F) (fun x _ => hX x) (mul_nonneg K.B₃_pos.le hε) (by rw [mul_comm]; exact (le_div_iff₀ hL0).1 hεs)
    (fun j _ hj2 x ν ρ hx => hP j (hj2.trans hk) x ν ρ (Finset.subset_inter ((hx.trans Finset.inter_subset_right).trans hZW) (hx.trans Finset.inter_subset_left))) hi b.1 b.2
    (Finset.mem_inter.2 ⟨hZΩ (Scales.mem_bondsWithin.1 hb).1, (Scales.mem_bondsWithin.1 hb).1⟩) (Finset.mem_inter.2 ⟨hZΩ (Scales.mem_bondsWithin.1 hb).2, (Scales.mem_bondsWithin.1 hb).2⟩)
  rw [← mul_assoc] at hTr
  obtain ⟨ν, x⟩ := b
  obtain ⟨hx, hx'⟩ := Scales.mem_bondsWithin.1 hb
  have hcellZ : ∀ {z : Site C.size}, z ∈ Z → (C.cells n hk.le).centre ((C.cells n hk.le).cubeOf z) ∈ Z := fun hz => (hZn.mem_iff_centre _).1 hz
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · -- the factors of the ends
    have hfac : ∀ z ∈ Z, ‖((outerTransport (TransportRule.mean C.toScales hr hG) (D.Ω (n + 1)) n hk (fieldAverage C.toScales hr n hk.le F) z : GLN) : Mat) - 1‖ ≤ s := fun z hz => by
      unfold outerTransport
      split_ifs with hzΩ
      · rw [OneMemClass.coe_one, Units.val_one, sub_self, norm_zero]; exact hs0
      · refine le_of_eq_of_le ?_ (hs z hz hzΩ)
        have hcell : ∀ w : Site (C.cellNum n), parent (C.cells n hk.le) (C.cells (n + 1) hk) w = parent (C.cells n hk.le) (C.cells (n + 1) hk) ((C.cells n hk.le).cubeOf z) →
            (C.cells n hk.le).centre w ∈ Z ∧ (C.cells n hk.le).centre w ∉ D.Ω (n + 1) := fun w hw => by
          have hdv := C.cells_side_dvd_cells hk.le hk n.le_succ
          have h1 : (C.cells (n + 1) hk).cubeOf ((C.cells n hk.le).centre w) = (C.cells (n + 1) hk).cubeOf z := (cubeOf_centre_eq_parent hdv w).trans (hw.trans (parent_cubeOf hdv z))
          refine ⟨(hZ1.mem_iff_centre _).2 ?_, fun h2 => hzΩ ((hΩ1.mem_iff_centre _).2 ?_)⟩
          · rw [h1]; exact (hZ1.mem_iff_centre _).1 hz
          · rw [← h1]; exact (hΩ1.mem_iff_centre _).1 h2
        rw [(TransportRule.mean C.toScales hr hG).transport_congr n hk (fieldAverage C.toScales hr n hk.le F) (Vd n) _ ((C.eqOnBlock_iff hk).2 fun ρ w h1 h2 =>
          hAn ρ w (hcell w h1).1 (hcell _ h2).1 (hcell w h1).2 (hcell _ h2).2)]
    have hdata : cubeData C hr (n + 1) hk (Vd (n + 1)) i ν x = fieldAverage C.toScales hr i hik (straightExt C.toScales (n + 1) hk (fieldAverage C.toScales hr (n + 1) hk F)) ν x := by
      refine (congrFun (congrFun (dite_eq_left hik) ν) x).trans (Label.fieldAverage_straightExt_congr (hi.trans n.le_succ) hk ν x fun hpar => ?_)
      have h1 : (C.cells (n + 1) hk).cubeOf ((C.cells i hik).centre x) = parent (C.cells i hik) (C.cells (n + 1) hk) x := cubeOf_centre_eq_parent hdvd1 x
      have h2 := (cubeOf_centre_eq_parent hdvd1 (x + unit (C.cellNum i) ν : Site (C.cellNum i))).trans hpar
      have h3 : ∀ {Y : Finset (Site C.size)}, (C.cells (n + 1) hk).IsUnion Y → (C.cells i hik).centre x ∈ Y → (C.cells (n + 1) hk).centre (parent (C.cells i hik) (C.cells (n + 1) hk) x) ∈ Y :=
        fun hY h => h1 ▸ (hY.mem_iff_centre _).1 h
      have h4 : ∀ {Y : Finset (Site C.size)}, (C.cells (n + 1) hk).IsUnion Y → (C.cells i hik).centre (x + unit _ ν) ∈ Y →
          (C.cells (n + 1) hk).centre ((parent (C.cells i hik) (C.cells (n + 1) hk) x : Site (C.cellNum (n + 1))) + unit _ ν) ∈ Y :=
        fun hY h => Eq.mp (congrArg (· ∈ _) (congrArg (C.cells (n + 1) hk).centre h2)) ((hY.mem_iff_centre _).1 h)
      exact (hA (n + 1) hk (ν, parent (C.cells i hik) (C.cells (n + 1) hk) x) (D.mem_layerBonds.2 ⟨(Scales.mem_bondsMeeting.1 hm).imp (h3 hΩ1) (h4 hΩ1),
        by rw [hΩ]; exact Finset.notMem_empty _, by rw [hΩ]; exact Finset.notMem_empty _⟩) (hZW (h3 hZ1 hx)) (hZW (h4 hZ1 hx'))).symm
    rw [transportedData_of_mem hik hm, mixedData_of_mem hik hm] at hTr
    rw [hdata]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hTr (norm_inv_mul_mul_carrier_sub_le _ _ _ (hfac _ hx) (hfac _ hx')))
  · rw [transportedData_of_notMem hik hm, mixedData_of_notMem hik hm] at hTr
    have hdata : cubeData C hr n hk.le (Vd n) i ν x = fieldAverage C.toScales hr i hik (straightExt C.toScales n hk.le (fieldAverage C.toScales hr n hk.le F)) ν x := by
      refine (congrFun (congrFun (dite_eq_left hik) ν) x).trans (Label.fieldAverage_straightExt_congr hi hk.le ν x fun hpar => ?_)
      have h1 : (C.cells n hk.le).cubeOf ((C.cells i hik).centre x) = parent (C.cells i hik) (C.cells n hk.le) x := cubeOf_centre_eq_parent hdvd x
      have h2 := (cubeOf_centre_eq_parent hdvd (x + unit (C.cellNum i) ν : Site (C.cellNum i))).trans hpar
      have hΩ1n := hΩ1.of_dvd (C.cells_side_dvd_cells hk.le hk n.le_succ)
      have h3 : ∀ {Y : Finset (Site C.size)}, (C.cells n hk.le).IsUnion Y → ((C.cells i hik).centre x ∈ Y ↔ (C.cells n hk.le).centre (parent (C.cells i hik) (C.cells n hk.le) x) ∈ Y) :=
        fun hY => h1 ▸ hY.mem_iff_centre _
      have h4 : ∀ {Y : Finset (Site C.size)}, (C.cells n hk.le).IsUnion Y → ((C.cells i hik).centre (x + unit _ ν) ∈ Y ↔
          (C.cells n hk.le).centre ((parent (C.cells i hik) (C.cells n hk.le) x : Site (C.cellNum n)) + unit _ ν) ∈ Y) :=
        fun hY => (hY.mem_iff_centre _).trans (iff_of_eq (congrArg (· ∈ _) (congrArg (C.cells n hk.le).centre h2)))
      have hm' := not_or.1 fun h => hm (Scales.mem_bondsMeeting.2 h)
      exact (hAn ν _ ((h3 hZn).1 hx) ((h4 hZn).1 hx') (fun h => hm'.1 ((h3 hΩ1n).2 h)) fun h => hm'.2 ((h4 hΩ1n).2 h)).symm
    rw [hdata]
    exact hTr

/-- **The minimiser of a step near a cube whose tests pass** (Core, `lem:old-tests`(ii)). -/
theorem exists_step_sub_cubeField_le [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ c₀ C₁ δ : ℝ, 0 < c₀ ∧ 0 < C₁ ∧ 0 < δ ∧
      ∀ {C : CubeSystem} {eMc : ℕ}, K.FitsCubes C eMc → ∀ {heMc : eMc ≤ C.mT} {n : ℕ} {hk : n < C.k}, 40 ≤ C.R (n + 1) →
      ∀ {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R}, eMc ≤ e → 27 ≤ R → D.Ω (n + 2) = ∅ →
      ∀ {h : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ h K.R₂) {Vd : Data G C.toScales}, Vd (n + 1) = stepAverage C.toScales hr n hk (Vd n) →
      ∀ (c : (C.s (n + 1) hk).Idx), cubeSupport C (n + 1) hk c 2 ⊆ D.Ω n → cubeSupport C (n + 1) hk c 2 ⊆ W.sites →
      ∀ {a t b s : ℝ}, 0 ≤ a → 0 ≤ t → t ≤ c₀ → 0 ≤ b → b ≤ c₀ → 0 ≤ s → s ≤ c₀ → K.IsTested hr hG C eMc heMc n hk c (Vd n) a t →
      (∀ p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → plaqCornerSites (n + 1) hk p ⊆ cubeSupport C (n + 1) hk c 4 → (plaqDev (Vd (n + 1)) p : ℝ) ≤ b) →
      IsRegularData hr D W.sites Vd b →
      (∀ z ∈ cubeSupport C (n + 1) hk c 2, ‖(((TransportRule.mean C.toScales hr hG).transport n hk (Vd n) ((C.cells n hk.le).cubeOf z) : GLN) : Mat) - 1‖ ≤ s) →
      ∀ {F : GField G C.size}, F = (axialMinimiser hr D W.sites hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v Vd).extend Vd.background →
      (∀ x μ ν, plaqCorners x μ ν ⊆ cubeSupport C (n + 1) hk c 1 ∩ D.Ω (n + 1) →
        (plaqDev F (x, μ, ν) : ℝ) ≤ (a + C₁ * (t + Real.exp (-δ * (C.M₂ * C.R (n + 1))) * (b + t + s))) * (C.spacing 0 / C.spacing (n + 1)) ^ 2) ∧
      ∀ b' ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk c 1),
        ‖((fieldAverage C.toScales hr n hk.le F b'.1 b'.2 : GLN) : Mat) - (fieldAverage C.toScales hr n hk.le (K.cubeField hr hG C eMc heMc (n + 1) hk c (Vd (n + 1))) b'.1 b'.2 : GLN)‖ ≤
          C₁ * (t + Real.exp (-δ * (C.M₂ * C.R (n + 1))) * (b + t + s)) := by
  obtain ⟨e₀, R₀, δ, C₂, hδ, hC₂, H₂⟩ := exists_norm_sub_le_of_close (G := G) hr hG L
  obtain ⟨c₃, C₃, hc₃, hC₃, H₃⟩ := exists_norm_sub_cubeField_le (G := G) hr hG L
  obtain ⟨cs, Cs, hcs, hCs, H₄⟩ := exists_cubeField_spec (G := G) hr hG L
  obtain ⟨cu, Cu, hcu, hCu, H₆⟩ := exists_norm_fieldAverage_step_sub_le (G := G) hr hG L
  refine ⟨e₀, R₀, fun K hK he hR => ?_⟩
  obtain ⟨c₅, hc₅, H₅⟩ := H₂ K hK he hR
  have hB := K.B₃_pos
  have hC₃0 : 0 < C₃ := one_pos.trans_le hC₃
  set T : ℝ := C₃ + 2 * Cs * K.B₃ + Cu * K.B₃ + 2 with hTdef
  have hT0 : 0 < T := by positivity
  refine ⟨min (min c₃ (c₃ / K.B₃)) (min (min c₅ (c₅ / (3 * T))) (min (min (cs / K.B₃) (cu / K.B₃)) K.a₁v)), C₂ * (C₃ + 2 * T * Real.exp (3 * δ)), δ / 2,
    lt_min (lt_min hc₃ (by positivity)) (lt_min (lt_min hc₅ (by positivity)) (lt_min (lt_min (by positivity) (by positivity)) K.a₁v_pos)), by positivity, half_pos hδ, ?_⟩
  intro C eMc hF heMc n hk hRn e he R _ D hle hR27 hΩ h W Vd hVd c hYΩ hYW a t b s ha ht htc hb hbc hs hsc hT hP' hreg₁ htr F hFe
  obtain rfl := hF.L_eq
  have hb₁ : K.B₃ * b ≤ c₃ := by rw [mul_comm]; exact (le_div_iff₀ hB).1 (hbc.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hb₂ : b ≤ c₅ := hbc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hb₃ : K.B₃ * b ≤ cs := by rw [mul_comm]; exact (le_div_iff₀ hB).1 (hbc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
  have hb₅ : K.B₃ * b ≤ cu := by rw [mul_comm]; exact (le_div_iff₀ hB).1 (hbc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
  have hb₄ : b ≤ K.a₁v := hbc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h3T : ∀ {q : ℝ}, q ≤ c₅ / (3 * T) → q * (3 * T) ≤ c₅ := fun hq => (le_div_iff₀ (mul_pos three_pos hT0)).1 hq
  have hbT := h3T (hbc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have htT := h3T (htc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hsT := h3T (hsc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have ht₁ : t ≤ c₃ := htc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have heMM : K.eM₁ ≤ eMc := le_of_mul_pow_le_pow (by have := C.three_le_L; omega) K.R₂_pos hF.mul_le
  have h2e : 2 ≤ eMc := by
    by_contra h2
    have h3 : C.L ^ eMc ≤ C.L := (Nat.pow_le_pow_right C.L_pos (by omega)).trans_eq (pow_one _)
    have h4 := (Nat.le_mul_of_pos_right K.R₂ (pow_pos C.L_pos K.eM₁)).trans (hF.mul_le.trans h3)
    have h5 := K.twentyOne_mul_le_R₂
    have := C.L_pos
    omega
  have hg : eMc + 1 ≤ C.mT + C.k := by have := C.eM₂_add_two_le; have := C.eM_le_mT; have := hF.le_eM₂; omega
  have hD : K.Fits D := fits_of_le rfl heMc hF.mul_le (Nat.pos_of_neZero R) hle D
  have hD₂ : K.Fits (cubeSeq C eMc K.M₁ heMc (n + 1) hk c) := fits_cubeSeq rfl hF.mul_le
  have hM₂ : 1 ≤ C.M₂ := pow_pos C.L_pos _
  have h40 : 40 * C.M₂ ≤ C.M₂ * C.R (n + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hRn
  have hcast : ((C.M₂ * C.R (n + 1) : ℕ) : ℝ) = C.M₂ * C.R (n + 1) := Nat.cast_mul _ _
  have h40' : (40 : ℝ) ≤ C.M₂ * C.R (n + 1) := by rw [← hcast]; exact_mod_cast (Nat.mul_le_mul_left 40 hM₂).trans h40
  have hLL : (0 : ℝ) ≤ (C.L : ℝ) ^ (n + 1) := pow_nonneg (Nat.cast_nonneg _) _
  have hreg₂ : IsRegularData hr (cubeSeq C eMc K.M₁ heMc (n + 1) hk c) (cubeSupport C (n + 1) hk c 4) (cubeData C hr (n + 1) hk (Vd (n + 1))) b :=
    isRegularData_cubeData hr hk _ (fun i hi => minimalΩ_of_lt hi) (isUnion_cubeSupport C (n + 1) hk c 4) hb hP'
  obtain ⟨hQ₂, hA₂, -, hL₂⟩ := H₄ hK hF (heMc := heMc) (by omega : 20 ≤ C.R (n + 1)) c hb hb₄ hreg₂
  obtain ⟨-, -, hA₁, -⟩ := hK.field_spec hD W hb hb₄ hreg₁ hFe
  set F₂ := K.cubeField hr hG C eMc heMc (n + 1) hk c (Vd (n + 1)) with hF₂
  set Y := cubeSupport C (n + 1) hk c 2 with hY
  have hcl : ∀ b' ∈ C.bondsWithin n hk.le Y, ‖((Vd n b'.1 b'.2 : GLN) : Mat) - (fieldAverage C.toScales hr n hk.le F₂ b'.1 b'.2 : GLN)‖ ≤ C₃ * t := by
    have h1 := (H₃ hK hF (by omega : 20 ≤ C.R (n + 1)) ha ht ht₁ hT (mul_nonneg hB.le hb) hb₁ (isUnion_cubeSupport C (n + 1) hk c 2) Finset.Subset.rfl (by rw [← hVd]; exact hQ₂)).1
    rw [← hVd] at h1
    exact h1
  have hY4 : Y ⊆ cubeSupport C (n + 1) hk c 4 := cubeSupport_mono C (n + 1) hk c (by norm_num)
  have hYu := isUnion_cubeSupport C (n + 1) hk c 2
  have hYn : (C.cells n hk.le).IsUnion Y := hYu.of_dvd (C.cells_side_dvd_cells hk.le hk n.le_succ)
  -- the sequence localised to `□'^{∼2}`
  set D' : DomainSeq C.toScales eMc heMc 27 := D.localisedSeq eMc K.M₁ Y heMc hle hR27 (n + 1) hk with hD'
  have hF' : K.Fits D' := fits_of_le rfl heMc hF.mul_le (by norm_num) le_rfl _
  set W' : D'.Support K.eM₁ h K.R₂ := localisedSeqSupport (D := D) (heMc := heMc) (heMc_le := hle) (hR := hR27) (hp := hk) (X := Y)
    ((isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by have := hF.le_eM₂; omega))) (hg := hg)
    (fun _ ↦ (isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by have := hF.le_eM₂; omega))) (pow_pos C.L_pos _) hF.mul_le with hW'
  have hΩ'e : ∀ i, n + 1 < i → D'.Ω i = ∅ := fun i hi => localisedSeq_Ω_of_lt hi
  have hΩ' : ∀ i, i ≤ n + 1 → D'.Ω i = D.Ω i ∩ minimalDomain C.toScales eMc K.M₁ Y i := fun i hi => localisedSeq_Ω_of_le hi
  have h₂D : ∀ i, D'.Ω i ⊆ (cubeSeq C eMc K.M₁ heMc (n + 1) hk c).Ω i := fun i => by
    rcases le_or_gt i (n + 1) with hi | hi
    · rw [cubeSeq, hΩ' i hi, minimalSeq_Ω_of_le hi]; exact Finset.inter_subset_right.trans (minimalDomain_mono hY4 i)
    · rw [hΩ'e i hi]; exact Finset.empty_subset _
  set A := cubeSupport C (n + 1) hk c 1 with hAdef
  have hAY : A ⊆ Y := cubeSupport_mono C (n + 1) hk c one_le_two
  have hAu := isUnion_cubeSupport C (n + 1) hk c 1
  have hdist : DistGE ((C.M₂ * C.R (n + 1) - 20 * C.M₂) * C.L ^ (n + 1)) (minimalDomain C.toScales eMc K.M₁ Y (n + 1))ᶜ A :=
    hF.distGE_minimalDomain heMc (by omega : 20 ≤ C.R (n + 1)) c 1
  have hhalf : (C.M₂ * C.R (n + 1) : ℝ) / 2 ≤ ((C.M₂ * C.R (n + 1) - 20 * C.M₂ : ℕ) : ℝ) := by
    have h1 : C.M₂ * C.R (n + 1) ≤ 2 * (C.M₂ * C.R (n + 1) - 20 * C.M₂) := by omega
    have h2 : ((C.M₂ * C.R (n + 1) : ℕ) : ℝ) ≤ 2 * ((C.M₂ * C.R (n + 1) - 20 * C.M₂ : ℕ) : ℝ) := by exact_mod_cast h1
    rw [hcast] at h2
    linarith only [h2]
  have hAm : A ⊆ minimalDomain C.toScales eMc K.M₁ Y (n + 1) := fun x hx => hdist.mem_of_dinf_le (Nat.mul_pos (by omega) (pow_pos C.L_pos _)) hx (by rw [dinf_self]; exact Nat.zero_le _)
  have hmanti : ∀ {i}, i ≤ n + 1 → minimalDomain C.toScales eMc K.M₁ Y (n + 1) ⊆ minimalDomain C.toScales eMc K.M₁ Y i := fun hi => minimalDomain_anti hi
  -- the differences of the averages
  have hself₁ : ∀ b' ∈ C.bondsWithin n hk.le Y, (C.cells n hk.le).centre b'.2 ∉ D.Ω (n + 1) → (C.cells n hk.le).centre (b'.2 + unit _ b'.1) ∉ D.Ω (n + 1) →
      fieldAverage C.toScales hr n hk.le F b'.1 b'.2 = Vd n b'.1 b'.2 := fun b' hb' h1 h2 =>
    have h3 := Scales.mem_bondsWithin.1 hb'
    hA₁ n hk.le b' (D.mem_layerBonds.2 ⟨Or.inl (hYΩ h3.1), h1, h2⟩) (hYW h3.1) (hYW h3.2)
  have hdiff : ∀ i (hi : i ≤ n) (b' : Fin 4 × Site (C.cellNum i)), b' ∈ C.bondsWithin i (hi.trans hk.le) Y →
      ‖((fieldAverage C.toScales hr i (hi.trans hk.le) F b'.1 b'.2 : GLN) : Mat) - (fieldAverage C.toScales hr i (hi.trans hk.le) F₂ b'.1 b'.2 : GLN)‖ ≤ T * (b + t + s) := by
    intro i hi b' hb'
    have h0 := Scales.mem_bondsWithin.1 hb'
    have h2 := hL₂ hb₃ i (hi.trans n.le_succ) b' hb'
    rw [norm_sub_rev] at h2
    obtain ⟨h3, h4⟩ := H₆ hK hD (h2e.trans hle) hΩ W hb hb₄ hb₅ hreg₁ hFe
      (fun hg => (isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by have := hF.le_eM₂; omega))) hYu hYΩ hYW (fun z hz _ => htr z hz) hs i hi b' hb'
    have h8 : T * (b + t + s) = C₃ * t + 2 * (Cs * (K.B₃ * b)) + Cu * (K.B₃ * b) + 2 * s + ((C₃ + 2) * b + (2 * Cs * K.B₃ + Cu * K.B₃ + 2) * t + (C₃ + 2 * Cs * K.B₃ + Cu * K.B₃) * s) := by
      rw [hTdef]; ring
    have h9 : 0 ≤ (C₃ + 2) * b + (2 * Cs * K.B₃ + Cu * K.B₃ + 2) * t + (C₃ + 2 * Cs * K.B₃ + Cu * K.B₃) * s := by positivity
    have h10 : 0 ≤ C₃ * t := by positivity
    have h11 : 0 ≤ Cs * (K.B₃ * b) := by positivity
    by_cases hm : b' ∈ C.bondsMeeting i (hi.trans hk.le) (D.Ω (n + 1))
    · have h6 := norm_sub_le_norm_sub_add_norm_sub ((fieldAverage C.toScales hr i (hi.trans hk.le) F b'.1 b'.2 : GLN) : Mat) (cubeData C hr (n + 1) hk (Vd (n + 1)) i b'.1 b'.2 : GLN)
        (fieldAverage C.toScales hr i (hi.trans hk.le) F₂ b'.1 b'.2 : GLN)
      linarith only [h2, h3 hm, h6, h8, h9, h10, h11]
    · have hdvd := C.cells_side_dvd_cells (hi.trans hk.le) hk.le hi
      have h5 := norm_cubeData_sub_le (hr := hr) hk (Vd n) (Vd (n + 1)) hi b'.1 b'.2 (s := C₃ * t + Cs * (K.B₃ * b)) (by positivity) fun hpar => by
        have hp1 : (C.cells n hk.le).centre (parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) b'.2) ∈ Y := by
          have e := cubeOf_centre_eq_parent hdvd b'.2
          have h4 := (hYn.mem_iff_centre _).1 h0.1
          rwa [e] at h4
        have hp2 : (C.cells n hk.le).centre ((parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) b'.2 : Site (C.cellNum n)) + unit _ b'.1) ∈ Y :=
          Eq.mp (congrArg (· ∈ Y) (congrArg (C.cells n hk.le).centre ((cubeOf_centre_eq_parent hdvd (b'.2 + unit (C.cellNum i) b'.1 : Site (C.cellNum i))).trans hpar)))
            ((hYn.mem_iff_centre _).1 h0.2)
        have h6 := hcl (b'.1, parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) b'.2) (Scales.mem_bondsWithin.2 ⟨hp1, hp2⟩)
        have h7 := hL₂ hb₃ n n.le_succ (b'.1, parent (C.cells i (hi.trans hk.le)) (C.cells n hk.le) b'.2) (Scales.mem_bondsWithin.2 ⟨hp1, hp2⟩)
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h6 h7)
      have h6 := norm_sub_le_norm_sub_add_norm_sub ((fieldAverage C.toScales hr i (hi.trans hk.le) F b'.1 b'.2 : GLN) : Mat) (cubeData C hr n hk.le (Vd n) i b'.1 b'.2 : GLN)
        (fieldAverage C.toScales hr i (hi.trans hk.le) F₂ b'.1 b'.2 : GLN)
      have h7 := norm_sub_le_norm_sub_add_norm_sub ((cubeData C hr n hk.le (Vd n) i b'.1 b'.2 : GLN) : Mat) (cubeData C hr (n + 1) hk (Vd (n + 1)) i b'.1 b'.2 : GLN)
        (fieldAverage C.toScales hr i (hi.trans hk.le) F₂ b'.1 b'.2 : GLN)
      linarith only [h2, h4 hm, h5, h6, h7, h8, h9, hs]
  have hβ₁₂ : C₃ * t ≤ T * (b + t + s) := by
    have h8 : T * (b + t + s) = C₃ * t + (T * b + T * s + (2 * Cs * K.B₃ + Cu * K.B₃ + 2) * t) := by rw [hTdef]; ring
    have h9 : 0 ≤ T * b + T * s + (2 * Cs * K.B₃ + Cu * K.B₃ + 2) * t := by positivity
    linarith only [h8, h9]
  set d : ℝ := (C.M₂ * C.R (n + 1) : ℝ) / 2 - 3 with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith only [h40']
  have key := H₅ D _ D' hD hD₂ hF' (fun i => localisedSeq_Ω_subset i) h₂D W
    (cubeSeqSupport C (heMc := heMc) (hj := hk) (c := c) (heM₁ := h) K.R₂_pos hF.mul_le hF.le_eM₂) W' hYW hY4
    (hreg₁.mono hb₂) (hreg₂.mono hb₂) (F₁ := F) (F₂ := F₂) hFe rfl (A := A) hAY (J := n + 1) (hΩ'e _ (n + 1).lt_succ_self) hd0 (mul_nonneg hC₃0.le ht) hβ₁₂
    (by have : T * (b + t + s) = (b * (3 * T) + t * (3 * T) + s * (3 * T)) / 3 := by ring
        linarith only [this, hbT, htT, hsT]) (fun i hi b' hb' h1 h2 => by
      obtain ⟨hor, hn1, hn2⟩ := D'.mem_layerBonds.1 hb'
      have hin : i ≤ n + 1 := by
        by_contra hin
        rw [hΩ'e i (by omega)] at hor
        exact hor.elim (Finset.notMem_empty _) (Finset.notMem_empty _)
      have hbW : b' ∈ C.bondsWithin i hi Y := Scales.mem_bondsWithin.2 ⟨h1, h2⟩
      rcases hin.eq_or_lt with rfl | hlt
      · -- the order `n + 1`: both averages are `V_{n+1}`
        rw [hΩ' _ le_rfl] at hor
        have h3 := hA₁ (n + 1) hk b' (D.mem_layerBonds.2 ⟨hor.imp (fun h => (Finset.mem_inter.1 h).1) fun h => (Finset.mem_inter.1 h).1,
          by rw [hΩ]; exact Finset.notMem_empty _, by rw [hΩ]; exact Finset.notMem_empty _⟩) (hYW h1) (hYW h2)
        rw [h3, hA₂ b' hbW, sub_self, norm_zero]
        exact ⟨(mul_nonneg hC₃0.le ht).trans hβ₁₂, Or.inl (mul_nonneg hC₃0.le ht)⟩
      have hin' : i ≤ n := Nat.lt_succ_iff.1 hlt
      refine ⟨hdiff i hin' b' hbW, ?_⟩
      -- a bond with an end off `Ω_{n+1}(□'^{∼2})` is far
      have hfar : ∀ e₂ : Site C.size, e₂ ∉ minimalDomain C.toScales eMc K.M₁ Y (n + 1) → dinf e₂ ((C.cells i hi).centre b'.2) ≤ C.L ^ (n + 1) →
          ∀ w ∈ A, (d + 2) * (C.L : ℝ) ^ (n + 1) ≤ dinf w ((C.cells i hi).centre b'.2) := fun e₂ he₂ hee w hw => by
        have h3 := hdist e₂ (Finset.mem_compl.2 he₂) w hw
        have h4 := dinf_triangle w ((C.cells i hi).centre b'.2) e₂
        rw [dinf_comm w e₂, dinf_comm _ e₂] at h4
        have h5 : (C.M₂ * C.R (n + 1) - 20 * C.M₂) * C.L ^ (n + 1) ≤ dinf w ((C.cells i hi).centre b'.2) + C.L ^ (n + 1) := by omega
        have h6 : (((C.M₂ * C.R (n + 1) - 20 * C.M₂ : ℕ) : ℝ)) * (C.L : ℝ) ^ (n + 1) ≤ dinf w ((C.cells i hi).centre b'.2) + (C.L : ℝ) ^ (n + 1) := by exact_mod_cast h5
        have h7 := mul_le_mul_of_nonneg_right hhalf hLL
        have h8 : (d + 2) * (C.L : ℝ) ^ (n + 1) = (C.M₂ * C.R (n + 1) : ℝ) / 2 * (C.L : ℝ) ^ (n + 1) - (C.L : ℝ) ^ (n + 1) := by rw [hd]; ring
        linarith only [h6, h7, h8]
      by_cases hm1 : (C.cells i hi).centre b'.2 ∈ minimalDomain C.toScales eMc K.M₁ Y (n + 1)
      swap
      · exact Or.inr (hfar _ hm1 (by rw [dinf_self]; exact Nat.zero_le _))
      by_cases hm2 : (C.cells i hi).centre (b'.2 + unit _ b'.1) ∈ minimalDomain C.toScales eMc K.M₁ Y (n + 1)
      swap
      · exact Or.inr (hfar _ hm2 (by
          rw [dinf_comm]
          exact ((C.cells i hi).dinf_centre_add_unit_le b'.2 b'.1).trans (by rw [C.cells_side]; exact Nat.pow_le_pow_right C.L_pos hin)))
      left
      rw [hΩ' (i + 1) (by omega)] at hn1 hn2
      have h3 : (C.cells i hi).centre b'.2 ∉ D.Ω (i + 1) := fun h => hn1 (Finset.mem_inter.2 ⟨h, hmanti (by omega) hm1⟩)
      have h4 : (C.cells i hi).centre (b'.2 + unit _ b'.1) ∉ D.Ω (i + 1) := fun h => hn2 (Finset.mem_inter.2 ⟨h, hmanti (by omega) hm2⟩)
      rcases hin'.eq_or_lt with rfl | hlt'
      · rw [hself₁ b' hbW h3 h4]
        exact hcl b' hbW
      · exact absurd (D.Ω_anti (Nat.succ_le_of_lt hlt') (hYΩ h1)) h3)
  -- the two claims
  obtain ⟨-, hPU⟩ := (hK.cubeTest_le_iff hF c ha).1 hT.test
  rw [← hVd] at hPU
  have hexp : Real.exp (-δ * d) = Real.exp (3 * δ) * Real.exp (-(δ / 2) * (C.M₂ * C.R (n + 1))) := by rw [← Real.exp_add, hd]; congr 1; ring
  have hE := Real.exp_pos (-(δ / 2) * (C.M₂ * C.R (n + 1)))
  have hE2 := Real.exp_pos (3 * δ)
  have h4 : C₂ * (C₃ * t + Real.exp (-δ * d) * (T * (b + t + s))) ≤ C₂ * (C₃ + 2 * T * Real.exp (3 * δ)) * (t + Real.exp (-(δ / 2) * (C.M₂ * C.R (n + 1))) * (b + t + s)) := by
    rw [hexp, mul_assoc C₂]
    refine mul_le_mul_of_nonneg_left ?_ hC₂.le
    have h5 : 0 ≤ C₃ * (Real.exp (-(δ / 2) * (C.M₂ * C.R (n + 1))) * (b + t + s)) + 2 * T * Real.exp (3 * δ) * t +
      T * Real.exp (3 * δ) * (Real.exp (-(δ / 2) * (C.M₂ * C.R (n + 1))) * (b + t + s)) := by positivity
    linarith only [h5]
  refine ⟨fun x μ ν hx => ?_, fun b' hb' => (key.1 hk.le b' (fun x hx => ?_) fun x hx => ?_).trans h4⟩
  · have h1 := key.2 μ ν x (n + 1) hk (Finset.subset_inter (hx.trans Finset.inter_subset_left) (by
      rw [hΩ' _ le_rfl]; exact Finset.subset_inter (hx.trans Finset.inter_subset_right) ((hx.trans Finset.inter_subset_left).trans hAm)))
    have h2 := hPU x μ ν (hx.trans Finset.inter_subset_left)
    have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (C.spacing 0 / C.spacing (n + 1)))
    have h7 : (plaqDev F (x, μ, ν) : ℝ) - plaqDev F₂ (x, μ, ν) ≤ C₂ * (C₃ * t + Real.exp (-δ * d) * (T * (b + t + s))) * (C.spacing 0 / C.spacing (n + 1)) ^ 2 := (le_abs_self _).trans h1
    linarith only [h2, h6, h7]
  all_goals
    have hAn := hAu.of_dvd (C.cells_side_dvd_cells hk.le hk n.le_succ)
    have hxA : x ∈ A := by
      rw [hAn.mem_iff_centre x]
      rcases Scales.mem_bondCells.1 hx with h | h <;> rw [h]
      · exact (Scales.mem_bondsWithin.1 hb').1
      · exact (Scales.mem_bondsWithin.1 hb').2
  · rw [← D'.toDomSeq.mem_iff, mem_toDomSeq_Ω, hΩ' n n.le_succ]
    exact Finset.mem_inter.2 ⟨hYΩ (hAY hxA), hmanti n.le_succ (hAm hxA)⟩
  · have hsc : D'.toDomSeq.sc x ≤ n + 1 := by
      by_contra h1
      have h2 : x ∈ D'.Ω (n + 2) := by rw [← mem_toDomSeq_Ω, D'.toDomSeq.mem_iff]; omega
      rw [hΩ'e _ (n + 1).lt_succ_self] at h2
      exact Finset.notMem_empty _ h2
    exact (hAu.of_dvd (C.cells_side_dvd_cells (D'.toDomSeq.sc_le x) hk hsc)) x hxA

/-- **The minimiser of a step near a cube well inside the new region** (Core, `lem:old-tests`(iii)). -/
theorem exists_step_sub_cubeField_le_inside [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ c₀ C₁ δ : ℝ, 0 < c₀ ∧ 0 < C₁ ∧ 0 < δ ∧
      ∀ {C : CubeSystem} {eMc : ℕ}, K.FitsCubes C eMc → ∀ {heMc : eMc ≤ C.mT} {n : ℕ} {hk : n < C.k}, 40 ≤ C.R (n + 1) →
      ∀ {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R}, eMc ≤ e → D.Ω (n + 2) = ∅ →
      ∀ {h : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ h K.R₂) {Vd : Data G C.toScales},
      ∀ (c : (C.s (n + 1) hk).Idx), cubeSupport C (n + 1) hk c 4 ⊆ D.Ω (n + 1) →
      ∀ {b : ℝ}, 0 ≤ b → b ≤ c₀ →
      (∀ p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → plaqCornerSites (n + 1) hk p ⊆ cubeSupport C (n + 1) hk c 4 → (plaqDev (Vd (n + 1)) p : ℝ) ≤ b) →
      IsRegularData hr D W.sites Vd b →
      ∀ {F : GField G C.size}, F = (axialMinimiser hr D W.sites hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v Vd).extend Vd.background →
      ∀ b' ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk c 3),
        ‖((fieldAverage C.toScales hr n hk.le F b'.1 b'.2 : GLN) : Mat) - (fieldAverage C.toScales hr n hk.le (K.cubeField hr hG C eMc heMc (n + 1) hk c (Vd (n + 1))) b'.1 b'.2 : GLN)‖ ≤
          C₁ * (Real.exp (-δ * (C.M₂ * C.R (n + 1))) * b) := by
  obtain ⟨e₀, R₀, δ, C₂, hδ, hC₂, H₂⟩ := exists_norm_sub_le_of_close (G := G) hr hG L
  obtain ⟨cu, Cu, hcu, hCu, H₆⟩ := exists_norm_fieldAverage_step_sub_le (G := G) hr hG L
  refine ⟨e₀, R₀, fun K hK he hR => ?_⟩
  obtain ⟨c₅, hc₅, H₅⟩ := H₂ K hK he hR
  have hB := K.B₃_pos
  set T : ℝ := Cu * K.B₃ with hTdef
  have hT0 : 0 < T := by positivity
  refine ⟨min (min c₅ (c₅ / T)) (min (cu / K.B₃) K.a₁v), C₂ * (T * Real.exp (2 * δ)), δ / 2,
    lt_min (lt_min hc₅ (by positivity)) (lt_min (by positivity) K.a₁v_pos), by positivity, half_pos hδ, ?_⟩
  intro C eMc hF heMc n hk hRn e he R _ D hle hΩ h W Vd c hYΩ b hb hbc hP' hreg₁ F hFe
  obtain rfl := hF.L_eq
  have hb₂ : b ≤ c₅ := hbc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hbT : b * T ≤ c₅ := (le_div_iff₀ hT0).1 (hbc.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hb₅ : K.B₃ * b ≤ cu := by rw [mul_comm]; exact (le_div_iff₀ hB).1 (hbc.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb₄ : b ≤ K.a₁v := hbc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have heMM : K.eM₁ ≤ eMc := le_of_mul_pow_le_pow (by have := C.three_le_L; omega) K.R₂_pos hF.mul_le
  have h2e : 2 ≤ eMc := by
    by_contra h2
    have h3 : C.L ^ eMc ≤ C.L := (Nat.pow_le_pow_right C.L_pos (by omega)).trans_eq (pow_one _)
    have h4 := (Nat.le_mul_of_pos_right K.R₂ (pow_pos C.L_pos K.eM₁)).trans (hF.mul_le.trans h3)
    have h5 := K.twentyOne_mul_le_R₂
    have := C.L_pos
    omega
  have hg : eMc + 1 ≤ C.mT + C.k := by have := C.eM₂_add_two_le; have := C.eM_le_mT; have := hF.le_eM₂; omega
  have hD : K.Fits D := fits_of_le rfl heMc hF.mul_le (Nat.pos_of_neZero R) hle D
  have hD₂ : K.Fits (cubeSeq C eMc K.M₁ heMc (n + 1) hk c) := fits_cubeSeq rfl hF.mul_le
  have hM₂ : 1 ≤ C.M₂ := pow_pos C.L_pos _
  have h40 : 40 * C.M₂ ≤ C.M₂ * C.R (n + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hRn
  have hcast : ((C.M₂ * C.R (n + 1) : ℕ) : ℝ) = C.M₂ * C.R (n + 1) := Nat.cast_mul _ _
  have h40' : (40 : ℝ) ≤ C.M₂ * C.R (n + 1) := by rw [← hcast]; exact_mod_cast (Nat.mul_le_mul_left 40 hM₂).trans h40
  have hLL : (0 : ℝ) ≤ (C.L : ℝ) ^ (n + 1) := pow_nonneg (Nat.cast_nonneg _) _
  have hYW : cubeSupport C (n + 1) hk c 4 ⊆ W.sites := hYΩ.trans ((D.Ω_anti (Nat.succ_le_succ (Nat.zero_le n))).trans W.Ω_one_subset)
  have hreg₂ : IsRegularData hr (cubeSeq C eMc K.M₁ heMc (n + 1) hk c) (cubeSupport C (n + 1) hk c 4) (cubeData C hr (n + 1) hk (Vd (n + 1))) b :=
    isRegularData_cubeData hr hk _ (fun i hi => minimalΩ_of_lt hi) (isUnion_cubeSupport C (n + 1) hk c 4) hb hP'
  obtain ⟨-, -, hA₁, -⟩ := hK.field_spec hD W hb hb₄ hreg₁ hFe
  set W₂ := cubeSeqSupport C (heMc := heMc) (hj := hk) (c := c) (heM₁ := h) K.R₂_pos hF.mul_le hF.le_eM₂ with hW₂
  set F₂ := K.cubeField hr hG C eMc heMc (n + 1) hk c (Vd (n + 1)) with hF₂
  obtain ⟨-, -, hA₂, -⟩ := hK.field_spec hD₂ W₂ hb hb₄ hreg₂ (F := F₂) rfl
  set D₂ := cubeSeq C eMc K.M₁ heMc (n + 1) hk c with hD₂def
  have hΩ₂e : ∀ i, n + 1 < i → D₂.Ω i = ∅ := fun i hi => minimalΩ_of_lt hi
  have hΩ₂1 : D₂.Ω (n + 1) ⊆ cubeSupport C (n + 1) hk c 4 := (D₂.Ω_anti (Nat.succ_le_succ (Nat.zero_le n))).trans minimalSeq_Ω_one_subset
  have h₁D : ∀ i, D₂.Ω i ⊆ D.Ω i := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [D.Ω_zero]; exact Finset.subset_univ _
    rcases le_or_gt i (n + 1) with hi | hi
    · exact ((D₂.Ω_anti h0).trans minimalSeq_Ω_one_subset).trans (hYΩ.trans (D.Ω_anti hi))
    · rw [hΩ₂e i hi]; exact Finset.empty_subset _
  set A := cubeSupport C (n + 1) hk c 3 with hAdef
  have hAY : A ⊆ cubeSupport C (n + 1) hk c 4 := cubeSupport_mono C (n + 1) hk c (by norm_num)
  have hAu := isUnion_cubeSupport C (n + 1) hk c 3
  have hYu := isUnion_cubeSupport C (n + 1) hk c 4
  have hdist : DistGE ((C.M₂ * C.R (n + 1) - 20 * C.M₂) * C.L ^ (n + 1)) (D₂.Ω (n + 1))ᶜ A := by
    rw [hD₂def, cubeSeq, minimalSeq_Ω_of_le le_rfl]; exact hF.distGE_minimalDomain heMc (by omega : 20 ≤ C.R (n + 1)) c 3
  have hhalf : (C.M₂ * C.R (n + 1) : ℝ) / 2 ≤ ((C.M₂ * C.R (n + 1) - 20 * C.M₂ : ℕ) : ℝ) := by
    have h1 : C.M₂ * C.R (n + 1) ≤ 2 * (C.M₂ * C.R (n + 1) - 20 * C.M₂) := by omega
    have h2 : ((C.M₂ * C.R (n + 1) : ℕ) : ℝ) ≤ 2 * ((C.M₂ * C.R (n + 1) - 20 * C.M₂ : ℕ) : ℝ) := by exact_mod_cast h1
    rw [hcast] at h2
    linarith only [h2]
  have hAΩ : A ⊆ D₂.Ω (n + 1) := fun x hx => hdist.mem_of_dinf_le (Nat.mul_pos (by omega) (pow_pos C.L_pos _)) hx (by rw [dinf_self]; exact Nat.zero_le _)
  have hself : cubeData C hr (n + 1) hk (Vd (n + 1)) (n + 1) = Vd (n + 1) := (dite_eq_left hk).trans (fieldAverage_straightExt_self C.toScales hr hk _)
  set d : ℝ := (C.M₂ * C.R (n + 1) : ℝ) / 2 - 2 with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith only [h40']
  have key := H₅ D D₂ D₂ hD hD₂ hD₂ h₁D (fun i => Finset.Subset.rfl) W W₂ W₂ hYW Finset.Subset.rfl
    (hreg₁.mono hb₂) (hreg₂.mono hb₂) (F₁ := F) (F₂ := F₂) hFe rfl (A := A) hAY (J := n + 1) (hΩ₂e _ (n + 1).lt_succ_self) hd0 (β₁ := 0) (β₂ := T * b) le_rfl (by positivity)
    (by rw [mul_comm]; exact hbT) (fun i hi b' hb' h1 h2 => by
      obtain ⟨hor, hn1, -⟩ := D₂.mem_layerBonds.1 hb'
      have hin : i ≤ n + 1 := by
        by_contra hin
        rw [hΩ₂e i (by omega)] at hor
        exact hor.elim (Finset.notMem_empty _) (Finset.notMem_empty _)
      have h4 := hA₂ i hi b' hb' h1 h2
      rcases hin.eq_or_lt with rfl | hlt
      · have h3 := hA₁ (n + 1) hk b' (D.mem_layerBonds.2 ⟨Or.inl (hYΩ h1), by rw [hΩ]; exact Finset.notMem_empty _, by rw [hΩ]; exact Finset.notMem_empty _⟩) (hYW h1) (hYW h2)
        rw [h3, h4, hself, sub_self, norm_zero]
        exact ⟨by positivity, Or.inl le_rfl⟩
      have hin' : i ≤ n := Nat.lt_succ_iff.1 hlt
      constructor
      · have h5 := (H₆ hK hD (h2e.trans hle) hΩ W hb hb₄ hb₅ hreg₁ hFe
          (fun hg => (isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by have := hF.le_eM₂; omega))) hYu (hYΩ.trans (D.Ω_anti n.le_succ)) hYW
          (s := 0) (fun z hz hz' => absurd (hYΩ hz) hz') le_rfl i hin' b' (Scales.mem_bondsWithin.2 ⟨h1, h2⟩)).1 (Scales.mem_bondsMeeting.2 (Or.inl (hYΩ h1)))
        rw [h4]
        refine h5.trans (le_of_eq ?_)
        rw [hTdef]; ring
      · right
        intro w hw
        have h3 := hdist _ (Finset.mem_compl.2 fun h => hn1 (D₂.Ω_anti (Nat.succ_le_succ hin') h)) w hw
        have h5 : (C.M₂ * C.R (n + 1) - 20 * C.M₂) * C.L ^ (n + 1) ≤ dinf w ((C.cells i hi).centre b'.2) := by rw [dinf_comm]; exact h3.trans (Nat.sub_le _ _)
        have h6 : (((C.M₂ * C.R (n + 1) - 20 * C.M₂ : ℕ) : ℝ)) * (C.L : ℝ) ^ (n + 1) ≤ dinf w ((C.cells i hi).centre b'.2) := by exact_mod_cast h5
        refine le_trans ?_ h6
        rw [hd, sub_add_cancel]
        exact mul_le_mul_of_nonneg_right hhalf hLL)
  have hexp : Real.exp (-δ * d) = Real.exp (2 * δ) * Real.exp (-(δ / 2) * (C.M₂ * C.R (n + 1))) := by rw [← Real.exp_add, hd]; congr 1; ring
  intro b' hb'
  have hcell : ∀ x ∈ C.bondCells hk.le b', x ∈ A := fun x hx => by
    rw [(hAu.of_dvd (C.cells_side_dvd_cells hk.le hk n.le_succ)).mem_iff_centre x]
    rcases Scales.mem_bondCells.1 hx with h | h <;> rw [h]
    · exact (Scales.mem_bondsWithin.1 hb').1
    · exact (Scales.mem_bondsWithin.1 hb').2
  refine (key.1 hk.le b' (fun x hx => ?_) fun x hx => ?_).trans (le_of_eq ?_)
  · rw [← D₂.toDomSeq.mem_iff, mem_toDomSeq_Ω]
    exact D₂.Ω_anti n.le_succ (hAΩ (hcell x hx))
  · have hsc : D₂.toDomSeq.sc x ≤ n + 1 := by
      by_contra h1
      have h2 : x ∈ D₂.Ω (n + 2) := by rw [← mem_toDomSeq_Ω, D₂.toDomSeq.mem_iff]; omega
      rw [hΩ₂e _ (n + 1).lt_succ_self] at h2
      exact Finset.notMem_empty _ h2
    exact (hAu.of_dvd (C.cells_side_dvd_cells (D₂.toDomSeq.sc_le x) hk hsc)) x (hcell x hx)
  · rw [hexp]; ring

end MinimiserConstants

end WilsonLoop

end CoreLean

end
