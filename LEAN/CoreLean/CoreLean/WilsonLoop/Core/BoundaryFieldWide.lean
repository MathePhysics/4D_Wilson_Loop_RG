module

public import CoreLean.WilsonLoop.Core.BoundaryFieldFrame

/-!
# The third field near the boundary of its domain, with the decay of the width of the collars

The regions `X^{∼-1}` of the sources of the third field lie at the distance `MR_na_n` from the complements of their components. So the field decays near the boundary of its domain as `e^{-cMR_n}`, and not only as `e^{-cM}`: for small couplings this is smaller than
every number which depends on the constants of the chain (Core, `lem:boundary-field-third`, `eq:boundary-constants`).

## Main statements

* `Label.AreSmallOld.IsSourceRegion.exists_exp_le_of_distGE`: the decay between the sources and the sites near the boundary, for regions at the distance `WMa_n` from the complements of the components.
* `Label.AreSmallOld.IsSourceRegion.unit_paramCubeSourceField_le_of_distGE`: the bound of a field with a source near the boundary of its domain with this decay.

## References

* Core, `lem:boundary-field-third`, `eq:boundary-field-condition`, `lem:distance`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Lattices SeqDom SequenceIndex Transports WalkFamilies WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R : ℕ} {he : e ≤ C.mT} [NeZero R] {κ : ℝ} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {D : DomainSeq C.toScales e he R} {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {Λ : Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)}

namespace Label.AreSmallOld.IsSourceRegion

/-- **The decay between the sources and the sites near a site `y` at the boundary of the domain**, if the regions of the sources lie at the distance `WMa_n` from the complements of their components (Core, `lem:boundary-field-third`, "The distances"). -/
theorem exists_exp_le_of_distGE (hS : h𝒳.IsSourceRegion hL Λ D) (hR : 2 ≤ R) {W : ℕ} (hW : ∀ X ∈ 𝒳, DistGE (W * (C.M * C.L ^ n)) (Λ X) ((C.pi n ℓ.ord_le).unionSites X)ᶜ) {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Cubes.IsUnionOfComponents 𝒳 Y) {y x : Site C.size} {r : ℕ}
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) r) (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ r) (hr : r + 4 * C.L ^ n ≤ 2 * (C.M * C.L ^ n)) {δ : ℝ} (hδ : 0 ≤ δ) (hδM : 2 ≤ δ * C.M) (hx : dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1) :
    ∃ d : ℝ, (∀ X ∈ 𝒳, ∀ w ∈ Λ X, ∀ z, dinf w z ≤ C.L ^ n → d ≤ D.siteDist z (SmallFieldBlocks.bc D.toDomSeq x)) ∧
      Real.exp (-(δ * d)) ≤ 16 * Real.exp (-(δ / 2 * ((W - 2) * C.M))) * (1 / 4) ^ (n - D.toDomSeq.sc y) := by
  have hp₀ : 0 < C.L ^ D.toDomSeq.sc y := Nat.pow_pos C.L_pos
  have hp : C.L ^ D.toDomSeq.sc y ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos (hS.sc_le y)
  have hL₀ : (0 : ℝ) < (C.L : ℝ) ^ n := pow_pos (by exact_mod_cast C.L_pos) _
  have hM₀ : (0 : ℝ) < C.M := by exact_mod_cast Nat.pow_pos C.L_pos
  have hmem {A : Finset (Site C.size)} (h : y ∈ siteNbhd A r) : x ∈ siteNbhd A (r + 2 * C.L ^ n) := by
    obtain ⟨p, hp', hyp⟩ := mem_siteNbhd.1 h
    refine mem_siteNbhd.2 ⟨p, hp', ?_⟩
    have h₁ : dinf x p ≤ dinf x y + dinf y p := dinf_triangle x y p
    rw [dinf_comm x y] at h₁
    omega
  have hsc : D.toDomSeq.sc x ≤ D.toDomSeq.sc y + 1 := by
    refine D.toDomSeq.sc_le_succ_of_dinf_le (Nat.cast_nonneg _) ?_
    change (dinf y x : ℝ) ≤ ((R * C.L ^ e : ℕ) : ℝ) * (C.L : ℝ) ^ D.toDomSeq.sc y
    have h₂ : C.L ^ D.toDomSeq.sc y + 1 ≤ R * C.L ^ e * C.L ^ D.toDomSeq.sc y :=
      (by omega : _ ≤ 2 * C.L ^ D.toDomSeq.sc y).trans (Nat.mul_le_mul_right _ (hR.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.L_pos))))
    exact_mod_cast hx.trans h₂
  have h₂ : (1 / 4 : ℝ) ^ (n - D.toDomSeq.sc x) ≤ 4 * (1 / 4) ^ (n - D.toDomSeq.sc y) := by
    have h₃ : n - D.toDomSeq.sc y ≤ n - D.toDomSeq.sc x + 1 := by omega
    have h₄ := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) h₃
    rw [pow_succ] at h₄
    linarith only [h₄]
  obtain ⟨y', hy'e⟩ : ∃ y' : Site C.size, y' = SmallFieldBlocks.bc D.toDomSeq x := ⟨_, rfl⟩
  have hxy' : dinf x y' ≤ C.L ^ n := by
    have h := (dinf_bc_lt (S := D.toSeqDom) (x.cast D.size_eq_N0)).le
    rw [D.bc_toSeqDom_cast, dinf_cast, D.sc_toSeqDom_cast] at h
    rw [hy'e]
    exact h.trans (Nat.pow_le_pow_right C.L_pos (hS.sc_le x))
  -- the distance of the width
  have hwide (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : X ∈ 𝒳) (w : Site C.size) (hw : w ∈ Λ X) (z : Site C.size) (hwz : dinf w z ≤ C.L ^ n) : ((W - 2) * C.M : ℝ) ≤ D.siteDist z y' := by
    refine le_trans ?_ (D.dinf_div_pow_le_siteDist hS.Ω_succ z y')
    rw [le_div_iff₀ hL₀]
    obtain ⟨p, hp', hxp⟩ := mem_siteNbhd.1 (hmem hy)
    obtain ⟨q, hq, hxq⟩ := mem_siteNbhd.1 (hmem hy')
    obtain ⟨v, hv, hxv⟩ : ∃ v ∉ (C.pi n ℓ.ord_le).unionSites X, dinf x v ≤ r + 2 * C.L ^ n := by
      by_cases h : (X ∩ Y).Nonempty
      · exact ⟨q, fun h' ↦ mem_compl.1 hq (CubeGrid.unionSites_mono (hY X hX h) h'), hxq⟩
      · exact ⟨p, fun h' ↦ h ⟨_, mem_inter.2 ⟨CubeGrid.mem_unionSites.1 h', CubeGrid.mem_unionSites.1 hp'⟩⟩, hxp⟩
    have h₁ : W * (C.M * C.L ^ n) ≤ dinf w v - 1 := hW X hX w hw v (mem_compl.2 hv)
    have h₃ : dinf w v ≤ dinf w z + dinf z v := dinf_triangle w z v
    have h₄ : dinf z v ≤ dinf z y' + dinf y' v := dinf_triangle z y' v
    have h₅ : dinf y' v ≤ dinf y' x + dinf x v := dinf_triangle y' x v
    rw [dinf_comm y' x] at h₅
    have h₆ : W * (C.M * C.L ^ n) ≤ dinf z y' + 2 * (C.M * C.L ^ n) := by omega
    have h₇ : ((W * (C.M * C.L ^ n) : ℕ) : ℝ) ≤ ((dinf z y' + 2 * (C.M * C.L ^ n) : ℕ) : ℝ) := by exact_mod_cast h₆
    push_cast at h₇
    linarith only [h₇]
  refine ⟨max ((W - 2) * C.M : ℝ) (max (5 * C.M : ℝ) (27 * C.M * ((n - D.toDomSeq.sc x : ℕ) - 1))), fun X hX w hw z hwz ↦ ?_, ?_⟩
  · rw [← hy'e]
    refine max_le (hwide X hX w hw z hwz) ?_
    rw [hy'e]
    exact hS.le_siteDist hY hX hw hwz (hmem hy) (hmem hy') (by omega)
  · obtain ⟨d, hd⟩ : ∃ d : ℝ, d = max ((W - 2) * C.M : ℝ) (max (5 * C.M : ℝ) (27 * C.M * ((n - D.toDomSeq.sc x : ℕ) - 1))) := ⟨_, rfl⟩
    have hd₁ : ((W - 2) * C.M : ℝ) ≤ d := hd ▸ le_max_left _ _
    have hd₂ : (5 * C.M : ℝ) ≤ d := hd ▸ (le_max_left _ _).trans (le_max_right _ _)
    have hd₃ : 27 * C.M * (((n - D.toDomSeq.sc x : ℕ) : ℝ) - 1) ≤ d := hd ▸ (le_max_right _ _).trans (le_max_right _ _)
    rw [← hd]
    have h₃ : Real.exp (-(δ / 2 * d)) ≤ 4 * (1 / 4) ^ (n - D.toDomSeq.sc x) := by
      refine (exp_neg_le_four_mul_four_pow hδ hδM hd₂ hd₃).trans ?_
      have h₄ : Real.exp (-(δ * C.M)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hδM])
      have h₅ : (0 : ℝ) ≤ (1 / 4) ^ (n - D.toDomSeq.sc x) := by positivity
      have h₆ := mul_le_mul_of_nonneg_right h₄ h₅
      linarith only [h₆]
    have h₄ : Real.exp (-(δ / 2 * d)) ≤ Real.exp (-(δ / 2 * ((W - 2) * C.M))) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd₁ (half_pos (hδ.lt_of_ne fun h ↦ by rw [← h] at hδM; norm_num at hδM)).le))
    calc Real.exp (-(δ * d)) = Real.exp (-(δ / 2 * d)) * Real.exp (-(δ / 2 * d)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(δ / 2 * ((W - 2) * C.M))) * (4 * (4 * (1 / 4) ^ (n - D.toDomSeq.sc y))) :=
        mul_le_mul h₄ (h₃.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = _ := by ring

/-- **A field of the chain with a source, in a frame near the boundary of its domain** (Core, `lem:boundary-field-third`, "The bound"), with the decay of the distance `WMa_n` of the sources from the complements of their components. The constraint field `𝔟` lives on the bonds with an end
in a region of sources and is at most `r₀` in the units, and the source term decays from a set `𝒩` in these regions (`eq:cut-source-supposition`, with the number `ρ`), of the weighted distance `q` from the sites near `y`. -/
theorem unit_paramCubeSourceField_le_of_distGE {A₀ B Y : Finset (C.pi n ℓ.ord_le).Idx} {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size} {𝔧 : Form1 N C.size} {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {r₀ ρ α : ℝ} {eMc W : ℕ} {U : Config N C.size} {A' : Form1 N C.size}
    {y : Site C.size} (hS : h𝒳.IsSourceRegion hL Λ D) (hW : ∀ X ∈ 𝒳, DistGE (W * (C.M * C.L ^ n)) (Λ X) ((C.pi n ℓ.ord_le).unionSites X)ᶜ) (heMc : eMc + 2 ≤ C.eM) (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hβ : E.β ≤ 1) (hθ : 2 ≤ E.θ / 4 * C.M) (h : D.IsCubeFieldDefined E A₀ s F B)
    (hF : F.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes A₀ s)))
    (h𝔟 : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ∈ G.lieC ∧ c.ac * ‖𝔟 c‖ ≤ r₀)
    (h𝔟₀ : ∀ c, 𝔟 c ≠ 0 → ∃ X ∈ 𝒳, (c.1.2.2, D.lbondSite c) ∈ C.bondsMeeting c.scale c.2.1 (Λ X)) (hr₀ : 0 ≤ r₀) (hU : U.IsGaugeField) (hα : α ≤ 1) {V : Finset (Site C.size)}
    (hFU : F.IsOverOn D U α A' (siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) (9 * (C.L ^ eMc * C.L ^ n)) ∩ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ (9 * (C.L ^ eMc * C.L ^ n)) ∩ V))
    (hV : D.toDomSeq.sc y ≠ 0 → ∀ x, dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1 → x ∈ V) {e' R' : ℕ} {he' : e' ≤ C.mT} (𝔖 : LocalisedSetting he R he' R') (h𝔖 : 𝔖.D = D)
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) (7 * (C.L ^ eMc * C.L ^ n))) (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ (7 * (C.L ^ eMc * C.L ^ n))) {𝒩 : Finset (Site C.size)} {q : ℝ} (hρ : 0 ≤ ρ)
    (h𝔧 : D.DecaysFrom 𝒩 (F.config.cast D.size_eq_N0) E.β (E.θ / 2) ρ (D.cubeForce E A₀ s F 𝔧)) (h𝒩 : ∀ v ∈ 𝒩, ∃ X ∈ 𝒳, v ∈ Λ X)
    (hq : ∀ x, dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1 → ∀ v ∈ 𝒩, q ≤ D.siteDist v (SmallFieldBlocks.bc D.toDomSeq x)) (hc₁₂ : Real.exp (112 * κ) * (16 * r₀ + ρ) ≤ E.c₁₂) :
    unitNorm U (AdF1 F.gauge⁻¹ (D.paramCubeSourceField E A₀ s F 𝔧 𝔟)) (𝔖.D.spacingAt y) y + 𝔖.unitHolder E.β U (AdF1 F.gauge⁻¹ (D.paramCubeSourceField E A₀ s F 𝔧 𝔟)) y ≤
      boundaryFieldConst C.L E.C₁₉ E.θ * Real.exp (112 * κ - E.θ / 8 * ((W - 2) * C.M)) * (r₀ + Real.exp (-(E.θ / 4 * q)) * ρ) * (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y) := by
  have hR : 12 * C.L ≤ R := E.hR
  have hL₀ : 0 < C.L := C.L_pos
  have hC : 0 ≤ E.C₁₉ := E.hC
  have hc : 0 ≤ summationC1 C.L (1 / 2) (E.θ / 2) := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  have hr16 : 0 ≤ 16 * r₀ := mul_nonneg (by norm_num) hr₀
  have hrow := fun c hc ↦ DomainSeq.gaugeRow_mem_and_norm_le hF h𝔟 (c := c) hc
  rw [congrArg (·.spacingAt y) h𝔖, congrArg (·.toDomSeq.sc y) h𝔖]
  -- the norms of the blocks near `y`
  have key (x : Site C.size) (hx : dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1) :
      yNorm (F.config.cast D.size_eq_N0) E.β (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeSourceField E A₀ s F 𝔧 𝔟))) (blkPt (x.cast D.size_eq_N0)) ≤
        E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * (1 * Real.exp (112 * κ) * (16 * r₀) / 1) + Real.exp (112 * κ) * ρ * Real.exp (-(E.θ / 4 * q))) *
          (16 * Real.exp (-(E.θ / 8 * ((W - 2) * C.M))) * (1 / 4) ^ (n - D.toDomSeq.sc y)) := by
    obtain ⟨d, hd, he⟩ := hS.exists_exp_le_of_distGE (by omega) hW hY hy hy' (C.seven_mul_add_le hL heMc n) (δ := E.θ / 4) (by have := E.hθ; positivity) hθ hx
    rw [div_div, show (4 * 2 : ℝ) = 8 by norm_num] at he
    refine (D.decaysFrom_paramCubeSourceField_of_le (y := blkPt (x.cast D.size_eq_N0)) (t := d) (q := q) h le_rfl (.of_isBoundedOn hF h𝔟 h𝔧 zero_le_one hr₀ (by rwa [one_mul]))
      (mul_le_mul_of_nonneg_left (D.cubeRowNorm_le (E := E) hr16 fun c hc ↦ (hrow c hc).2) (by positivity)) (fun c _ hc ↦ ?_) hρ h𝔧 fun v hv ↦ ?_).trans (mul_le_mul_of_nonneg_left he (by positivity))
    · have hin := DomainSeq.le_of_mem_layerBonds hS.Ω_succ (D.mem_layerBonds_lbondSite c)
      obtain ⟨X, hX, hcX⟩ := h𝔟₀ c hc
      obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hcX (Sym2.mem_mk_left _ _))
      rw [D.dF_blkPt_cast, D.siteDist_comm]
      exact hd X hX w hw _ (by rw [dinf_comm]; exact hzw.trans (Nat.pow_le_pow_right C.L_pos hin))
    · obtain ⟨X, hX, hvX⟩ := h𝒩 v hv
      rw [D.dF_blkPt_cast, D.siteDist_comm]
      linarith only [hd X hX v hvX v (by simp), hq x hx v hv]
  refine (𝔖.unit_le_of_yNorm h𝔖 (by omega) (by omega) hU E.hβ hβ hα
    (fun h₀ μ x hx ↦ hFU.config_eq x (mem_inter.2 ⟨hS.mem_boundary hy hy' hx, hV h₀ x hx⟩) μ)
    (fun h₀ μ x hx ↦ hFU.norm_le x (mem_inter.2 ⟨hS.mem_boundary hy hy' hx, hV h₀ x hx⟩) μ)
    (fun h₀ i x hx ↦ hFU.norm_gradU_le x (mem_inter.2 ⟨hS.mem_boundary hy hy' hx, hV h₀ x hx⟩) i) (by positivity) key).trans ?_
  rw [sub_eq_add_neg (112 * κ), Real.exp_add]
  unfold boundaryFieldConst
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = summationC1 C.L (1 / 2) (E.θ / 2) := ⟨_, rfl⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ, x₁ = Real.exp (-(E.θ / 4 * q)) * ρ := ⟨_, rfl⟩
  have hx₀ : 0 ≤ x₁ := hx₁ ▸ mul_nonneg (Real.exp_nonneg _) hρ
  rw [← hc₁] at hc ⊢
  have h₁ : 2048 * E.C₁₉ * c₁ * r₀ + 16 * E.C₁₉ * x₁ ≤ 2048 * E.C₁₉ * (c₁ + 1) * (r₀ + x₁) := by
    have h₂ : 0 ≤ E.C₁₉ * x₁ := mul_nonneg hC hx₀
    have h₃ : 0 ≤ E.C₁₉ * r₀ := mul_nonneg hC hr₀
    have h₄ : 0 ≤ E.C₁₉ * c₁ * x₁ := mul_nonneg (mul_nonneg hC hc) hx₀
    linarith only [h₂, h₃, h₄]
  calc _ = (18 + 25000 * (C.L : ℝ) ^ 4) * (Real.exp (112 * κ) * Real.exp (-(E.θ / 8 * ((W - 2) * C.M)))) * (1 / 4) ^ (n - D.toDomSeq.sc y) * (2048 * E.C₁₉ * c₁ * r₀ + 16 * E.C₁₉ * x₁) := by rw [hx₁]; ring
    _ ≤ (18 + 25000 * (C.L : ℝ) ^ 4) * (Real.exp (112 * κ) * Real.exp (-(E.θ / 8 * ((W - 2) * C.M)))) * (1 / 4) ^ (n - D.toDomSeq.sc y) * (2048 * E.C₁₉ * (c₁ + 1) * (r₀ + x₁)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by rw [hx₁]; ring

end Label.AreSmallOld.IsSourceRegion

end CoreLean.WilsonLoop

end
