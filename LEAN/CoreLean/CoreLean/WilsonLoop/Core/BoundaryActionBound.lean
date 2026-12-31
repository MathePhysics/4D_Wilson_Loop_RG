module

public import CoreLean.LatticeExpCount
public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.AxialSmallnessOp
public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.HistoryLayerPlaquettes
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.RegularCellSum
public import CoreLean.WilsonLoop.Core.SequenceLayers

/-!
# The remainder of the counterterm by base points

Core (`BALABAN_CORE.tex`), the proof of `thm:inductive`(iii) for the first family, "The counterterm by base points": the action with a weight `ψ`, `|ψ| ≤ 1`, which vanishes
outside `Ω^∼` and at the sites of `Ω` far from its complement, is bounded by the plaquettes of the layers.  Of the `L^{4i}` sites of a cell of the layer `i` in `Ω` at most
`8 L^j L^{3i}` lie within `L^j` of the complement (`CubeGrid.card_filter_near_compl_le`), and a plaquette based in the layer `i` is at most a multiple of `L^{-2i}`
(`Label.LayerPlaquettesLE.norm_plaq_sub_one_le`), so that its action is at most a multiple of `L^{-4i}`.
-/

@[expose] public section

open Finset _root_.CoreLean.Blocks
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The sites of a cube near its complement**: at most `8 r s³` sites of a cube of side `s` are at a distance less than `r` from the complement. -/
theorem CubeGrid.card_filter_near_compl_le {n : ℕ} [NeZero n] (g : CubeGrid n) (c : g.Idx) (r : ℕ) :
    #((g.sites c).filter fun x => ∃ y ∉ g.sites c, dinf x y < r) ≤ 8 * r * g.side ^ 3 := by
  classical
  obtain ⟨h, hh⟩ : ∃ h, h = (g.side - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin 4 → Finset (ZMod n), F = fun μ => univ.filter fun v => blockIdx g.side g.num v = c μ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → Finset (ZMod n), E = fun μ => univ.filter fun v => cd (v - blockCtr g.side (c μ)) ∈ Ico (h + 1 - r) (h + 1) := ⟨_, rfl⟩
  have hFc : ∀ μ, #(F μ) = g.side := fun μ => by
    rw [hF]
    exact card_filter_blockIdx_eq g.side_mul_num g.odd_side _
  have hEc : ∀ μ, #(E μ) ≤ 2 * r := fun μ => by
    have h1 : E μ = (univ.filter fun v : ZMod n => cd v ∈ Ico (h + 1 - r) (h + 1)).map (Equiv.addRight (blockCtr g.side (c μ))).toEmbedding := by
      ext v
      simp [hE, sub_eq_add_neg]
    have h2 : ∀ v ∈ univ.filter (fun v : ZMod n => cd v ∈ Ico (h + 1 - r) (h + 1)), cd v ∈ Ico (h + 1 - r) (h + 1) := fun v hv => (mem_filter.1 hv).2
    rw [h1, card_map, card_eq_sum_card_fiberwise h2]
    calc _ ≤ ∑ _k ∈ Ico (h + 1 - r) (h + 1), 2 := sum_le_sum fun k _ => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (card_cd_fiber_le k)
      _ ≤ 2 * r := by
        rw [sum_const, Nat.card_Ico, smul_eq_mul]
        omega
  have hsub : ((g.sites c).filter fun x => ∃ y ∉ g.sites c, dinf x y < r) ⊆ univ.biUnion fun μ => Fintype.piFinset (Function.update F μ (E μ)) := by
    intro x hx
    obtain ⟨hxc, y, hy, hxy⟩ := mem_filter.1 hx
    rw [sites, mem_siteBox, dinf_le_iff] at hxc
    rw [sites, mem_siteBox, dinf_le_iff, not_forall] at hy
    obtain ⟨μ, hμ⟩ := hy
    have h2 : cd (y μ - g.centre c μ) ≤ cd (y μ - x μ) + cd (x μ - g.centre c μ) := cd_sub_le _ _ _
    have h3 : cd (y μ - x μ) ≤ dinf x y := by
      rw [cd_sub_comm]
      exact cd_le_dinf x y μ
    have h4 := hxc μ
    refine mem_biUnion.2 ⟨μ, mem_univ _, Fintype.mem_piFinset.2 fun ν => ?_⟩
    rcases eq_or_ne ν μ with rfl | hν
    · rw [Function.update_self, hE]
      refine mem_filter.2 ⟨mem_univ _, mem_Ico.2 ?_⟩
      change h + 1 - r ≤ cd (x ν - g.centre c ν) ∧ cd (x ν - g.centre c ν) < h + 1
      omega
    · rw [Function.update_of_ne hν, hF]
      exact mem_filter.2 ⟨mem_univ _, (cd_sub_blockCtr_le_iff_eq g.side_mul_num g.odd_side _ _).1 (hxc ν)⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hone : ∀ μ : Fin 4, #(Fintype.piFinset (Function.update F μ (E μ))) ≤ 2 * r * g.side ^ 3 := fun μ => by
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ μ), Function.update_self]
    refine Nat.mul_le_mul (hEc μ) (le_of_eq ?_)
    rw [prod_congr rfl fun ν hν => by rw [Function.update_of_ne (ne_of_mem_erase hν), hFc ν], prod_const, card_erase_of_mem (mem_univ μ)]
    rfl
  calc _ ≤ ∑ _μ : Fin 4, 2 * r * g.side ^ 3 := sum_le_sum fun μ _ => hone μ
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring

variable {N : ℕ} [NeZero N]

/-- **The weighted action is bounded by the squares of the plaquettes** in the support of the weight. -/
theorem norm_weightedAction_le_sum_sq {n : ℕ} [NeZero n] {U : Config N n} {ψ : Site n → ℝ} {t : Site n → ℝ} (hψ : ∀ x, |ψ x| ≤ 1) (ht : ∀ x, ψ x ≠ 0 → t x ≤ 1 / 2)
    (hU : ∀ x, ψ x ≠ 0 → ∀ μ ν : Fin 4, μ < ν → ‖((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ t x) :
    ‖weightedAction ψ U‖ ≤ ∑ x ∈ univ.filter fun x => ψ x ≠ 0, 6 * t x ^ 2 := by
  have hsite : ∀ x, ‖∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (ψ x : ℂ) * actionTerm U μ ν x else 0‖ ≤ if ψ x ≠ 0 then 6 * t x ^ 2 else 0 := fun x => by
    split_ifs with hx
    · have : ∀ μ ν : Fin 4, ‖if μ < ν then (ψ x : ℂ) * actionTerm U μ ν x else 0‖ ≤ if μ < ν then t x ^ 2 else 0 := fun μ ν => by
        split_ifs with hμν
        · have h := hU x hx μ ν hμν
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hψ x)).trans ((one_sub_ntr_reW_le_sq (h.trans (ht x hx))).trans (pow_le_pow_left₀ (norm_nonneg _) h 2))
        · simp
      refine (norm_sum_le_of_le _ fun μ _ => norm_sum_le_of_le _ fun ν _ => this μ ν).trans_eq ?_
      simp only [Fin.sum_univ_four]
      simp only [Fin.isValue, lt_self_iff_false, ↓reduceIte, Fin.reduceLT]
      ring
    · simp [not_not.1 hx]
  refine (norm_sum_le_of_le _ fun x _ => hsite x).trans ?_
  rw [← sum_filter]

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **A plaquette based in the layer `i`** of `Ω₁` differs from one by at most a multiple of `L^{-2i}`. -/
theorem Label.LayerPlaquettesLE.norm_plaq_sub_one_le {U : GField G C.size} {ε : ℝ} (hU : ℓ.LayerPlaquettesLE U fun _ => ε) {x : Site C.size} (hx : x ∈ ℓ.Ω 1)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    ‖((plaq U.toConfig μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) / ((C.L : ℝ) ^ ℓ.toDomainSeq.toDomSeq.sc x) ^ 2 := by
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hL0 : 0 < (C.L : ℝ) := by linarith only [hL]
  obtain ⟨p, hp⟩ : ∃ p : Site C.size × Fin 4 × Fin 4, p = (x, μ, ν) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = ℓ.toDomainSeq.plaqMinLayer p := ⟨_, rfl⟩
  have hxn : ℓ.toDomainSeq.toDomSeq.sc x ≤ n := (ℓ.toDomainSeq.mem_layerOf_sc (X := univ) (mem_univ x) (by
    change x ∉ ℓ.Ω (n + 1)
    rw [ℓ.Ω_of_lt _ n.lt_succ_self]
    exact notMem_empty x)).1
  have hjx : j ≤ ℓ.toDomainSeq.toDomSeq.sc x := by
    rw [hj]
    exact ℓ.toDomainSeq.plaqMinLayer_le_sc (hp ▸ mem_plaqCorners_self x μ ν)
  have hxj : ℓ.toDomainSeq.toDomSeq.sc x ≤ j + 1 := by
    have h := ℓ.toDomainSeq.sc_le_plaqMinLayer_add_one (p := p) (by rw [hp]; exact hμν)
    rwa [← hj, hp] at h
  have h1 := hU j (hjx.trans hxn) x μ ν hμν (fun z hz => ℓ.mem_supportPlus_of_dinf_le hx (by
      have h2 := dinf_le_one_of_mem_plaqCorners hμν hz (mem_plaqCorners_self x μ ν)
      have h3 : 0 < C.M * C.L := Nat.mul_pos (pow_pos C.L_pos _) C.L_pos
      omega))
    (fun z hz => by rw [hj]; exact ℓ.toDomainSeq.plaqMinLayer_le_sc (by rw [hp]; exact hz))
    (by
      obtain ⟨z, hz, h⟩ := exists_mem_eq_inf' ⟨p.1, mem_plaqCorners_self ..⟩ ℓ.toDomainSeq.toDomSeq.sc (s := plaqCorners p.1 p.2.1 p.2.2)
      exact ⟨z, by rw [hp] at hz; exact hz, by rw [hj]; exact h.symm⟩)
  refine (norm_plaq_sub_one_le_sqrt_mul_plaqDev U (x, μ, ν)).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).2 ?_) (Real.sqrt_nonneg _)
  calc _ ≤ (plaqDev U (x, μ, ν) : ℝ) * ((C.L : ℝ) ^ (j + 1)) ^ 2 := by gcongr
    _ = (C.L : ℝ) ^ 2 * (((C.L : ℝ) ^ j) ^ 2 * plaqDev U (x, μ, ν)) := by ring
    _ ≤ _ := by gcongr

/-- **The bound of the remainder of the counterterm** (Core `sec:regular-values`, "The counterterm by base points"). -/
theorem Label.LayerPlaquettesLE.hasBoundaryActionBound {D : DensityCouplings N C} (hs : ℓ.Separated) {U : GField G C.size} {ε b : ℝ} (hε : 0 ≤ ε)
    (hsmall : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2) (hU : ℓ.LayerPlaquettesLE U fun _ => ε) (hb : 0 ≤ b) (hβ : ∀ j, 1 ≤ j → j ≤ n → |D.β j| ≤ b) :
    D.HasBoundaryActionBound ℓ U.toConfig (b * (48 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2)) := by
  classical
  intro j hj hj₁ hjn Ω hΩ ψ ⟨hψ, hout, hin⟩
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hL0 : 0 < (C.L : ℝ) := by linarith only [hL]
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  rw [← ha] at hsmall ⊢
  obtain ⟨sc, hsc⟩ : ∃ sc, sc = ℓ.toDomainSeq.toDomSeq.sc := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = (C.r j hj).enlargeSites 1 Ω := ⟨_, rfl⟩
  have hVΛ : V ⊆ ℓ.Λ j := by
    rw [hV]
    refine ((C.r j hj).enlargeSites_mono 1 hΩ.subset_innerΛ).trans ?_
    rw [Label.innerΛ, CubeGrid.shrinkSites, CubeGrid.enlargeSites_unionSites]
    exact (CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 _)).trans (CubeGrid.unionSites_inner_subset _)
  have hVΩ : V ⊆ ℓ.Ω j := hVΛ.trans (ℓ.Λ_subset_Ω j)
  have hψV : ∀ x, ψ x ≠ 0 → x ∈ V := fun x hx => by
    by_contra h
    exact hx (hout x (hV ▸ h))
  have hscj : ∀ x ∈ V, j ≤ sc x := fun x hx => by
    rw [hsc]
    exact (ℓ.toDomainSeq.toDomSeq.mem_iff x j).1 (ℓ.toDomainSeq.mem_toDomSeq_Ω.2 (hVΩ hx))
  have hscn : ∀ x, sc x ≤ n := fun x => by
    rw [hsc]
    exact (ℓ.toDomainSeq.mem_layerOf_sc (X := univ) (mem_univ x) (by
      change x ∉ ℓ.Ω (n + 1)
      rw [ℓ.Ω_of_lt _ n.lt_succ_self]
      exact notMem_empty x)).1
  have h1 : ‖weightedAction ψ U.toConfig‖ ≤ ∑ x ∈ univ.filter fun x => ψ x ≠ 0, 6 * (a / ((C.L : ℝ) ^ sc x) ^ 2) ^ 2 := by
    refine norm_weightedAction_le_sum_sq hψ (fun x _ => ?_) fun x hx μ ν hμν => ?_
    · exact (div_le_self ha0 (one_le_pow₀ (one_le_pow₀ hL))).trans hsmall
    · rw [ha, hsc]
      exact hU.norm_plaq_sub_one_le (ℓ.toDomainSeq.Ω_anti hj₁ (hVΩ (hψV x hx))) hμν.ne
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin (n + 1)), I = univ.filter fun i : Fin (n + 1) => j ≤ i := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset (Site C.size), S = fun i => univ.filter fun x => ψ x ≠ 0 ∧ sc x = i := ⟨_, rfl⟩
  have h2 : ∑ x ∈ univ.filter (fun x => ψ x ≠ 0), 6 * (a / ((C.L : ℝ) ^ sc x) ^ 2) ^ 2 = ∑ i ∈ I, (#(S i) : ℝ) * (6 * (a / ((C.L : ℝ) ^ (i : ℕ)) ^ 2) ^ 2) := by
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun x => ψ x ≠ 0) (t := I) (g := fun x => (⟨sc x, Nat.lt_succ_iff.2 (hscn x)⟩ : Fin (n + 1))) fun x hx => by
      rw [hI]
      exact mem_filter.2 ⟨mem_univ _, hscj x (hψV x (mem_filter.1 hx).2)⟩]
    refine sum_congr rfl fun i _ => ?_
    have h3 : (univ.filter fun x => ψ x ≠ 0).filter (fun x => (⟨sc x, Nat.lt_succ_iff.2 (hscn x)⟩ : Fin (n + 1)) = i) = S i := by
      ext x
      simp [hS, Fin.ext_iff]
    rw [h3, sum_congr rfl fun x hx => by rw [((mem_filter.1 (hS ▸ hx)).2.2 : sc x = i)], sum_const, nsmul_eq_mul]
  have h4 : ∀ i : Fin (n + 1), j ≤ i → #(S i) ≤ 8 * C.L ^ j * (C.L ^ (i : ℕ)) ^ 3 * ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) Ω +
      (C.L ^ (i : ℕ)) ^ 4 * ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) (V \ Ω) := fun i hi => by
    have hik : (i : ℕ) ≤ C.k := (Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le
    have hlay : ∀ x, sc x = i → (C.cells i hik).cubeOf x ∈ ℓ.toDomainSeq.layer i hik := fun x hx => ℓ.toDomainSeq.cubeOf_mem_layer_iff.2 (by rw [← hx, hsc])
    have hu : (C.cells i hik).IsUnion (layerOf ℓ.Ω n Ω i) := (hΩ.isUnion_layerOf hs hj₁ hi (Nat.lt_succ_iff.1 i.2)).of_dvd (CubeSystem.cells_side_dvd_pi hik)
    have hxl : ∀ x ∈ Ω, sc x = i → x ∈ layerOf ℓ.Ω n Ω i := fun x hx hxi => by
      rw [ℓ.layerOf_eq (Nat.lt_succ_iff.1 i.2), ← hxi, hsc]
      exact mem_inter.2 ⟨hx, ℓ.toDomainSeq.mem_sdiff_sc x⟩
    rw [← card_filter_add_card_filter_not (s := S i) (fun x => x ∈ Ω)]
    refine Nat.add_le_add (card_le_mul_card_image_of_maps_to (f := (C.cells i hik).cubeOf) (fun x hx => ?_) _ fun y hy => ?_)
      (card_le_mul_card_image_of_maps_to (f := (C.cells i hik).cubeOf) (fun x hx => ?_) _ fun y hy => ?_)
    · obtain ⟨hxS, hxΩ⟩ := mem_filter.1 hx
      have hxi : sc x = i := (mem_filter.1 (hS ▸ hxS)).2.2
      refine mem_inter.2 ⟨hlay x hxi, CubeGrid.mem_pointsIn.2 ?_⟩
      exact layerOf_subset _ _ _ _ (hu x (hxl x hxΩ hxi) (CubeGrid.centre_mem_sites _))
    · refine (card_le_card fun x hx => ?_).trans ((C.cells i hik).card_filter_near_compl_le y (C.L ^ j))
      obtain ⟨hxS, hxy⟩ := mem_filter.1 hx
      obtain ⟨hxS, hxΩ⟩ := mem_filter.1 hxS
      obtain ⟨-, hψx, hxi⟩ := mem_filter.1 (hS ▸ hxS)
      have hsub : (C.cells i hik).sites y ⊆ Ω := by
        rw [← hxy]
        exact (hu x (hxl x hxΩ hxi)).trans (layerOf_subset _ _ _ _)
      refine mem_filter.2 ⟨CubeGrid.mem_sites.2 hxy, ?_⟩
      by_contra hno
      exact hψx (hin x hxΩ fun z hz => not_lt.1 fun hlt => hno ⟨z, fun h => hz (hsub h), hlt⟩)
    · obtain ⟨hxS, hxΩ⟩ := mem_filter.1 hx
      obtain ⟨-, hψx, hxi⟩ := mem_filter.1 (hS ▸ hxS)
      exact mem_inter.2 ⟨hlay x hxi, CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, mem_sdiff.2 ⟨hψV x hψx, hxΩ⟩, rfl⟩⟩
    · refine (card_le_card fun x hx => ?_).trans ((C.cells i hik).card_sites y).le
      exact CubeGrid.mem_sites.2 (mem_filter.1 hx).2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul (hβ j hj₁ hjn) (h1.trans (h2.trans_le ?_)) (norm_nonneg _) hb
  rw [← hI, ← hV, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hji : j ≤ (i : ℕ) := by
    rw [hI] at hi
    exact (mem_filter.1 hi).2
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) Ω := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) (V \ Ω) := ⟨_, rfl⟩
  have h5 := h4 i hji
  rw [← hc₁, ← hc₂] at h5 ⊢
  have h6 : (#(S i) : ℝ) ≤ 8 * (C.L : ℝ) ^ j * ((C.L : ℝ) ^ (i : ℕ)) ^ 3 * c₁ + ((C.L : ℝ) ^ (i : ℕ)) ^ 4 * c₂ := by exact_mod_cast h5
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hji
  have hA : 0 < (C.L : ℝ) ^ j := by positivity
  have hB : 0 < (C.L : ℝ) ^ m := by positivity
  calc _ ≤ (8 * (C.L : ℝ) ^ j * ((C.L : ℝ) ^ (i : ℕ)) ^ 3 * c₁ + ((C.L : ℝ) ^ (i : ℕ)) ^ 4 * c₂) * (6 * (a / ((C.L : ℝ) ^ (i : ℕ)) ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = 48 * a ^ 2 * (((C.L : ℝ) ^ m)⁻¹ * c₁) + 6 * a ^ 2 * c₂ := by
        rw [hm, pow_add]
        field_simp
        ring
    _ ≤ 48 * a ^ 2 * (((C.L : ℝ) ^ m)⁻¹ * c₁) + 48 * a ^ 2 * c₂ := by gcongr; norm_num
    _ = _ := by
        rw [hm, Nat.add_sub_cancel_left]
        ring

/-- **The plaquettes near a cell are at most `a` in the unit `a_j`**: those which start at a site at which the function of a base point of the cell does not vanish. -/
def CubeSystem.HasSmallHatPlaquettes (C : CubeSystem) {j : ℕ} (hj : j ≤ C.k) (b : (C.pi j hj).Idx) (a : ℝ) (U : Config N C.size) : Prop :=
  ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b), ∀ x, (C.cells j hj).hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
    ‖((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a / ((C.L : ℝ) ^ j) ^ 2

/-- **The base point actions of a cell** (Core `sec:regular-values`, "The cells", the first two layers): the cell has `M⁴` points of `T^{(j)}`. -/
theorem CubeSystem.HasSmallHatPlaquettes.norm_cellAction_le [NeZero N] {j : ℕ} {hj : j ≤ C.k} {b : (C.pi j hj).Idx} {a : ℝ} {U : Config N C.size}
    (h : C.HasSmallHatPlaquettes hj b a U) (ha : a ≤ 1 / 2) :
    ‖∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b), weightedAction ((C.cells j hj).hat z) U‖ ≤ (C.M : ℝ) ^ 4 * (96 * a ^ 2) := by
  have hcard : #((C.cells j hj).pointsIn ((C.pi j hj).sites b)) = C.M ^ 4 := by
    rw [← CubeGrid.unionSites_singleton, CubeGrid.card_pointsIn_unionSites (C.cells_side_dvd_pi hj), card_singleton, one_mul, CubeSystem.pi_side, Scales.cells_side,
      Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (96 * a ^ 2) fun z hz => ?_).trans_eq ?_)
  · refine norm_weightedAction_hat_le ha fun x hx μ ν hμν => ?_
    rw [Scales.cells_side, Nat.cast_pow]
    exact h z hz x hx μ ν hμν
  · rw [hcard, nsmul_eq_mul, Nat.cast_pow]

/-- **The plaquettes near a cell in `Λ_j^{∼-1}`** are based in `Ω_j`. -/
theorem Label.LayerPlaquettesLE.hasSmallHatPlaquettes {U : GField G C.size} {ε : ℝ} (hε : 0 ≤ ε) (hU : ℓ.LayerPlaquettesLE U fun _ => ε) {j : ℕ} (hj : j ≤ C.k) (hj₁ : 1 ≤ j)
    {b : (C.pi j hj).Idx} (hb : b ∈ (C.pi j hj).inner (ℓ.innerΛ j hj)) : C.HasSmallHatPlaquettes hj b (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) U.toConfig := fun z hz x hx μ ν hμν => by
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have h1 : (C.cells j hj).centre z ∈ ℓ.innerΛ j hj := CubeGrid.mem_inner.1 hb (CubeGrid.mem_pointsIn.1 hz)
  have h2 : dinf ((C.cells j hj).centre z) x ≤ (C.r j hj).side := by
    refine (dinf_comm _ x).trans_le ((CubeGrid.dinf_lt_of_hat_ne_zero hx).le.trans ?_)
    rw [Scales.cells_side, CubeSystem.r_side]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
  have h3 : x ∈ ℓ.Ω j := ℓ.Λ_subset_Ω j (CubeGrid.unionSites_inner_subset _ (CubeGrid.mem_unionSites_of_mem_shrink h1 h2))
  have h4 : j ≤ ℓ.toDomainSeq.toDomSeq.sc x := (ℓ.toDomainSeq.toDomSeq.mem_iff x j).1 (ℓ.toDomainSeq.mem_toDomSeq_Ω.2 h3)
  refine (hU.norm_plaq_sub_one_le (ℓ.toDomainSeq.Ω_anti hj₁ h3) hμν.ne).trans ?_
  gcongr

end CoreLean.WilsonLoop

end
