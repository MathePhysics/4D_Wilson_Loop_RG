module

public import CoreLean.CoverPolarisation
public import CoreLean.LAIII2
public import CoreLean.LAIII12
public import CoreLean.LAConstituents
public import CoreLean.LAIII10

@[expose] public section

/-! # `prop:localised-action`(iii): the geometry of the constituents of the second kind

BALABAN_CORE.tex, proof of `prop:localised-action`(iii): "For the constituents of the second kind the same count
applies with `eq:constituent-action`: the cube `X'` has a diameter of at most `3a_j`, so that `X̂'` consists of at most
`2⁴` cubes, […] and `i_{X'} − 2 ⩽ λ(X_τ) ⩽ j + N_t`, the set being small."

* `dist_cubeX`: the sites of `X' = cubeX(j, z)` lie within `2a_j` of `z`.
* `card_hat_near`: the cubes of `π_n` which contain a point within `s` of a point `p`, `s` the side of `π_n`, are at
  most `4⁴` (`card_lat_points_le`).
* `level_pair_le`: a pair `(j, z)` which is not treated by its box has `λ(X_τ) ⩽ j + N_t`: its set `X_τ`, the cell of side
  `2a_j` about `z`, has the diameter `2a_j ⩽ Ma_{λ−1}` once `λ ⩾ j + 1`.
* `scale_pair_le`: a site of `X'` in `Ω_i`, `i ⩽ n`, has `i ⩽ j + N_t + 2`: otherwise `X_τ ⊂ Ω_{i−1}` (the separation of
  `Ω_i` from the complement of `Ω_{i−1}` exceeds `3a_j`), so `λ(X_τ) ⩾ i − 2` (`level_ge_of_sub`).
* `card_zeta_cell_le`: the count of `card_zeta_cube_le` for a cube of `π_j` whose sites lie in `Ω_{j−1}`, with the scale
  of the indices bounded below by the layers (`m ⩾ j − 3`, `Ma_j ⩽ L³Ma_m`): at most `2(L³ + 3)⁴ + 1` indices. -/

open Set Finset
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices DomainGrid SeqDom SequenceAverages StepCubes

variable (S : SeqDom)

/-- **The sites of `X'` lie within `2a_j` of its base point.** -/
theorem dist_cubeX {j : ℕ} {z y : Site (SequenceAverages.N0 S)} (hy : y ∈ DirectAction.cubeX S.L j z) :
    dist (S.ef y) (S.ef z) ≤ 2 * sp S.L S.k j := by
  rw [WalkFamilies.dist_ef_eq]
  have hd : Blocks.dinf y z ≤ S.L ^ j + 1 := Finset.sup_le fun μ _ => hy μ
  have hL1 : 1 ≤ S.L ^ j := Nat.one_le_pow _ _ S.Lpos
  have hd' : ((Blocks.dinf y z : ℕ) : ℝ) ≤ 2 * (S.L : ℝ) ^ j := by
    have : Blocks.dinf y z ≤ 2 * S.L ^ j := by omega
    exact_mod_cast this
  have ha := a0_pos S
  rw [WalkFamilies.sp_eq_a0 (S := S) j]
  calc ((Blocks.dinf y z : ℕ) : ℝ) * a0 S ≤ (2 * (S.L : ℝ) ^ j) * a0 S := mul_le_mul_of_nonneg_right hd' ha.le
    _ = 2 * ((S.L : ℝ) ^ j * a0 S) := by ring

/-- **A cube of `π_j` with a site in `Ω_j` lies in `Ω_j`**, so its sites lie in `Ω_j` together. -/
theorem omega_transfer_eq {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ S.k) {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j)) {x x' : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c) (hx' : S.ef x' ∈ cell (gridSide S (S.L ^ S.mM) j) c)
    (hxl : S.ef x ∈ S.Ω j) : S.ef x' ∈ S.Ω j := by
  obtain ⟨C, hCL, hΩ⟩ := S.cubes j hj1 hjk
  rw [hΩ] at hxl ⊢
  obtain ⟨c', hc'C, hxc'⟩ := mem_iUnion₂.1 hxl
  have hmj : S.mM + j ≤ S.mT + S.k := by have := S.mM_le; omega
  have he : c = c' := WalkFamilies.cell_unique (S := S) (m := S.mM) (n := j) hmj (c := c) (c' := c') (x := x) hc
    (hCL hc'C) hx hxc'
  exact mem_iUnion₂.2 ⟨c', hc'C, he ▸ hx'⟩

/-- **The indices whose functions do not vanish at a site of a cube of `π_j` in `Ω_{j−1}`** (see the module
documentation). -/
theorem card_zeta_cell_le {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    {j : ℕ} (hjn : j ≤ n) {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j)) :
    (Finset.univ.filter fun i : GIdx S n => ∃ x, S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c ∧
      S.ef x ∈ S.Ω (j - 1) ∧ seqZeta S n i (S.ef x) ≠ 0).card ≤ 2 * (S.L ^ 3 + 3) ^ 4 + 1 := by
  set I := Finset.univ.filter fun i : GIdx S n => ∃ x, S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c ∧
      S.ef x ∈ S.Ω (j - 1) ∧ seqZeta S n i (S.ef x) ≠ 0 with hI
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  -- the facts at a site where the function of a cube does not vanish
  have hfacts : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) (x : Site (SequenceAverages.N0 S)),
      S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c → S.ef x ∈ S.Ω (j - 1) → seqZeta S n (some ⟨m, k⟩) (S.ef x) ≠ 0 →
      S.ef x ∈ S.Ω ((m : ℕ) + 1) ∧ S.ef x ∉ S.Ω ((m : ℕ) + 3) ∧
        ‖c - cornerPt S m k.1‖ < (2 / 3 + (S.L : ℝ) ^ 3 / 2) * stepSide S m := by
    intro m k x hxc hxΩ hz
    obtain ⟨h1, h2, -, h4⟩ := scale_partition_iii hn hR hΩ m k hz
    have hin : S.ef x ∈ S.Ω ((m : ℕ) + 1) := by
      by_contra hno
      have := h2 _ hno
      rw [sub_self, norm_zero] at this
      linarith [stepSide_pos S m]
    refine ⟨hin, h4, ?_⟩
    -- the scale of the index: `m ⩾ j − 3`, so `Ma_j ⩽ L³Ma_m`
    have hmj : j ≤ (m : ℕ) + 3 := by
      by_contra hlt
      exact h4 (S.Ω_anti (by omega) hxΩ)
    have hcell : ‖S.ef x - c‖ ≤ gridSide S (S.L ^ S.mM) j / 2 := mem_cell.1 hxc
    have hside : gridSide S (S.L ^ S.mM) j ≤ (S.L : ℝ) ^ 3 * stepSide S m := by
      have e1 : gridSide S (S.L ^ S.mM) j = (S.L : ℝ) ^ S.mM * sp S.L S.k j := by unfold gridSide; push_cast; ring
      have e2 : (S.L : ℝ) ^ 3 * stepSide S m = (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ ((m : ℕ) + 3) * eta S.L S.k) := by
        unfold stepSide sp; rw [pow_add]; ring
      have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * eta S.L S.k := rfl
      have heta : 0 < eta S.L S.k := by have := Lattices.sp_pos (k := S.k) S.Lpos 0; simpa [sp] using this
      have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      have hpow : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ ((m : ℕ) + 3) := pow_le_pow_right₀ hL1 hmj
      rw [e1, e2, hsp]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow heta.le) (by positivity)
    calc ‖c - cornerPt S m k.1‖ = ‖(S.ef x - cornerPt S m k.1) - (S.ef x - c)‖ := by congr 1; abel
      _ ≤ ‖S.ef x - cornerPt S m k.1‖ + ‖S.ef x - c‖ := norm_sub_le _ _
      _ < 2 / 3 * stepSide S m + (S.L : ℝ) ^ 3 * stepSide S m / 2 := by linarith
      _ = (2 / 3 + (S.L : ℝ) ^ 3 / 2) * stepSide S m := by ring
  -- the transfer of `Ω_{m+1}` between two sites of the cube
  have htr : ∀ (m : ℕ) (x x' : Site (SequenceAverages.N0 S)), m ≤ n →
      S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c → S.ef x' ∈ cell (gridSide S (S.L ^ S.mM) j) c →
      S.ef x' ∈ S.Ω (j - 1) → S.ef x ∈ S.Ω (m + 1) → S.ef x' ∈ S.Ω (m + 1) := by
    intro m x x' hm hx hx' hx'Ω hxm
    rcases Nat.lt_or_ge j (m + 1) with hlt | hge
    · exact omega_transfer S hlt (by omega) hc hx hx' hxm
    · rcases Nat.lt_or_ge (m + 1) j with hlt' | hj'
      · exact S.Ω_anti (by omega) hx'Ω
      · have hmj : m + 1 = j := le_antisymm hge hj'
        subst hmj
        exact omega_transfer_eq S (by omega) (by omega) hc hx hx' hxm
  -- the corners near the centre, scale by scale
  set Kset : ∀ m : Fin (n + 1), Finset {k : Fin 4 → Fin (stepQ S m) // IsGood S m k} := fun m =>
    Finset.univ.filter fun k => ‖c - cornerPt S m k.1‖ < (2 / 3 + (S.L : ℝ) ^ 3 / 2) * stepSide S m with hKset
  have hKcard : ∀ m : Fin (n + 1), (Kset m).card ≤ (S.L ^ 3 + 3) ^ 4 := by
    intro m
    have hmk : (m : ℕ) ≤ S.k := by omega
    have hq : 0 < stepQ S m := by unfold stepQ; have := S.Lpos; positivity
    have hp := ellT_eq_stepQ S hmk
    have hs := stepSide_pos S m
    have hsub : (Kset m).map (Function.Embedding.subtype _) ⊆ Fintype.piFinset fun ν => Finset.univ.filter
        fun t : Fin (stepQ S m) => dist (((stepSide S m * (((t : ℕ) : ℝ) + 1 / 2) : ℝ)) : AddCircle (ellT S.L S.mT))
          (c ν) < (2 / 3 + (S.L : ℝ) ^ 3 / 2) * stepSide S m := by
      intro k hk
      obtain ⟨k', hk', rfl⟩ := Finset.mem_map.1 hk
      rw [Fintype.mem_piFinset]
      intro ν
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have h := (Finset.mem_filter.1 hk').2
      rw [dist_comm, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_pi_norm (c - cornerPt S m k'.1) ν) h
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_map, Fintype.card_piFinset] at h1
    refine h1.trans ((Finset.prod_le_prod fun ν _ => card_coord_near hs hq hp (c ν)
      (B := S.L ^ 3 + 2) (by push_cast; linarith)).trans ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the scales which occur
  by_cases hex : ∃ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), some ⟨m, k⟩ ∈ I
  · obtain ⟨m₀, hm₀, hmin⟩ : ∃ m₀ : Fin (n + 1), (∃ k, some ⟨m₀, k⟩ ∈ I) ∧
        ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), some ⟨m, k⟩ ∈ I → m₀ ≤ m := by
      classical
      have hne : (Finset.univ.filter fun m : Fin (n + 1) => ∃ k, some ⟨m, k⟩ ∈ I).Nonempty := by
        obtain ⟨m, k, h⟩ := hex
        exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, k, h⟩⟩
      refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun m k h => Finset.min'_le _ _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, k, h⟩)⟩
    obtain ⟨k₀, hk₀⟩ := hm₀
    obtain ⟨x₀, hx₀c, hx₀Ω, hx₀z⟩ := (Finset.mem_filter.1 hk₀).2
    obtain ⟨hx₀in, hx₀out, -⟩ := hfacts m₀ k₀ x₀ hx₀c hx₀Ω hx₀z
    set Ms := Finset.univ.filter fun m : Fin (n + 1) => (m : ℕ) = m₀ ∨ (m : ℕ) = (m₀ : ℕ) + 1 with hMs
    have hMcard : Ms.card ≤ 2 := by
      have hsub : Ms.map Fin.valEmbedding ⊆ {(m₀ : ℕ), (m₀ : ℕ) + 1} := by
        intro v hv
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hv
        rcases (Finset.mem_filter.1 hm).2 with h | h <;> simp [h]
      have := Finset.card_le_card hsub
      rw [Finset.card_map] at this
      exact this.trans (Finset.card_insert_le _ _)
    have hIsub : I ⊆ insert none ((Ms.sigma Kset).map ⟨some, Option.some_injective _⟩) := by
      intro i hi
      rcases i with _ | ⟨m, k⟩
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨⟨m, k⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩)
        · obtain ⟨x, hxc, hxΩ, hxz⟩ := (Finset.mem_filter.1 hi).2
          obtain ⟨hxin, hxout, -⟩ := hfacts m k x hxc hxΩ hxz
          have h1 : (m₀ : ℕ) ≤ m := hmin m k hi
          have h2 : S.ef x₀ ∈ S.Ω ((m : ℕ) + 1) := htr m x x₀ (by omega) hxc hx₀c hx₀Ω hxin
          have h3 : (m : ℕ) ≤ (m₀ : ℕ) + 1 := by
            by_contra hlt
            exact hx₀out (S.Ω_anti (by omega) h2)
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          show ((m : ℕ) = m₀ ∨ (m : ℕ) = (m₀ : ℕ) + 1)
          omega
        · obtain ⟨x, hxc, hxΩ, hxz⟩ := (Finset.mem_filter.1 hi).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfacts m k x hxc hxΩ hxz).2.2⟩
    refine (Finset.card_le_card hIsub).trans ((Finset.card_insert_le _ _).trans ?_)
    rw [Finset.card_map, Finset.card_sigma]
    have hsum : ∑ m ∈ Ms, (Kset m).card ≤ Ms.card * (S.L ^ 3 + 3) ^ 4 := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun m _ => hKcard m
    have := Nat.mul_le_mul_right ((S.L ^ 3 + 3) ^ 4) hMcard
    omega
  · push Not at hex
    have hIsub : I ⊆ {none} := by
      intro i hi
      rcases i with _ | ⟨m, k⟩
      · exact Finset.mem_singleton_self _
      · exact absurd hi (hex m k)
    exact (Finset.card_le_card hIsub).trans (by simp)


/-- **A pair which is not treated by its box has `λ(X_τ) ⩽ j + N_t`** (see the module documentation). -/
theorem level_pair_le {n : ℕ} (D : OldTermData S n) {j : ℕ} {z : Site (SequenceAverages.N0 S)}
    (hnot : ¬ TreatedByBox S D (OldTerm.pair j z)) (hM2 : 2 ≤ S.L ^ S.mM) :
    level S n (OldTerm.pair j z).set ≤ j + D.Nt := by
  by_contra hlt
  push Not at hlt
  refine hnot ⟨by simp only [OldTerm.scale]; omega, fun x hx y hy => ?_⟩
  simp only [OldTerm.set] at hx hy
  have h1 : ‖x - S.ef z‖ ≤ 2 * sp S.L S.k j / 2 := mem_cell.1 hx
  have h2 : ‖y - S.ef z‖ ≤ 2 * sp S.L S.k j / 2 := mem_cell.1 hy
  have h3 : ‖x - y‖ ≤ 2 * sp S.L S.k j := by
    calc ‖x - y‖ = ‖(x - S.ef z) - (y - S.ef z)‖ := by congr 1; abel
      _ ≤ ‖x - S.ef z‖ + ‖y - S.ef z‖ := norm_sub_le _ _
      _ ≤ 2 * sp S.L S.k j := by linarith
  refine h3.trans ?_
  -- `2a_j ⩽ Ma_{λ−1}`, `λ − 1 ⩾ j`
  have hle : j ≤ level S n (OldTerm.pair j z).set - 1 := by omega
  have hsp : sp S.L S.k j ≤ sp S.L S.k (level S n (OldTerm.pair j z).set - 1) := by
    unfold sp
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have heta : 0 < eta S.L S.k := by have := Lattices.sp_pos (k := S.k) S.Lpos 0; simpa [sp] using this
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hle) heta.le
  have hM : (2 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM2
  have hspos := Lattices.sp_pos (k := S.k) S.Lpos j
  unfold stepSide
  calc 2 * sp S.L S.k j ≤ (S.L : ℝ) ^ S.mM * sp S.L S.k j := mul_le_mul_of_nonneg_right hM hspos.le
    _ ≤ (S.L : ℝ) ^ S.mM * sp S.L S.k (level S n (OldTerm.pair j z).set - 1) :=
        mul_le_mul_of_nonneg_left hsp (by positivity)

/-- **The scales of the sites of `X'`**: a site of `cubeX(j, z)` in `Ω_i`, `i ⩽ n`, has `i ⩽ j + N_t + 2`, for a pair
`(j, z)` which is not treated by its box (see the module documentation). -/
theorem scale_pair_le {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (D : OldTermData S n) {j : ℕ}
    {z : Site (SequenceAverages.N0 S)} (hnot : ¬ TreatedByBox S D (OldTerm.pair j z)) (hM2 : 2 ≤ S.L ^ S.mM)
    {i : ℕ} (hin : i ≤ n) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ DirectAction.cubeX S.L j z)
    (hxi : S.ef x ∈ S.Ω i) : i ≤ j + D.Nt + 2 := by
  by_contra hlt
  push Not at hlt
  have hlev := level_pair_le S D hnot hM2
  -- the set of the pair lies in `Ω_{i−1}`
  have hsub : (OldTerm.pair j z).set ⊆ S.Ω (i - 2 + 1) := by
    intro y hy
    rw [show i - 2 + 1 = i - 1 by omega]
    by_contra hyΩ
    have hi1 : i - 1 + 1 = i := by omega
    have hsep := S.sep (i - 1) (by omega) (by omega) ⟨_, hyΩ⟩ ⟨S.ef x, by rw [hi1]; exact hxi⟩
    rw [hi1] at hsep
    have hsd := setDist_le (A := (S.Ω (i - 1))ᶜ) (B := S.Ω i) hyΩ hxi
    simp only [OldTerm.set] at hy
    have h1 : ‖y - S.ef z‖ ≤ 2 * sp S.L S.k j / 2 := mem_cell.1 hy
    have h2 := dist_cubeX S hx
    have h3 : dist y (S.ef x) ≤ 3 * sp S.L S.k j := by
      calc dist y (S.ef x) ≤ dist y (S.ef z) + dist (S.ef z) (S.ef x) := dist_triangle _ _ _
        _ ≤ 2 * sp S.L S.k j / 2 + 2 * sp S.L S.k j := by
            rw [dist_eq_norm, dist_comm]; exact add_le_add h1 h2
        _ = 3 * sp S.L S.k j := by ring
    -- `3a_j < RMa_{i−1}`
    have hle : j ≤ i - 1 := by omega
    have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
    have hsp : sp S.L S.k j ≤ sp S.L S.k (i - 1) := by
      unfold sp
      have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      have heta : 0 < eta S.L S.k := by have := Lattices.sp_pos (k := S.k) S.Lpos 0; simpa [sp] using this
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hle) heta.le
    have hRM : (54 : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      have : 54 ≤ S.R * S.L ^ S.mM := le_trans (by norm_num : 54 ≤ 27 * 2) (Nat.mul_le_mul hR hM2)
      exact_mod_cast this
    have h4 : 3 * sp S.L S.k j < ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (i - 1) := by
      calc 3 * sp S.L S.k j < 54 * sp S.L S.k j := by linarith
        _ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (i - 1) :=
          mul_le_mul hRM hsp hspj.le (by positivity)
    linarith
  have hlev' := level_ge_of_sub (S := S) (n := n) hR (by omega) (by omega) (by omega) hsub
  omega

/-- The sites of `X'` lie within `3a_j` of `Ω_j`: the pair has a site `x₀ ∈ Λ_j ⊂ Ω_j` within `a_j` of `z`. -/
theorem cubeX_near_omega {n : ℕ} (D : OldTermData S n) {j : ℕ} {z : Site (SequenceAverages.N0 S)}
    (hτ : (OldTerm.pair j z).Mem D) {y : Site (SequenceAverages.N0 S)} (hy : y ∈ DirectAction.cubeX S.L j z) :
    ∃ x₀, S.ef x₀ ∈ S.Ω j ∧ dist (S.ef y) (S.ef x₀) ≤ 3 * sp S.L S.k j := by
  obtain ⟨hj1, hjn, -, x₀, hx₀⟩ := hτ
  have hφ : D.φ j x₀ ≠ 0 := fun h => hx₀ (by rw [h, zero_mul])
  have hh : hBase S.L j z x₀ ≠ 0 := fun h => hx₀ (by rw [h, mul_zero])
  have hx₀Λ : S.ef x₀ ∈ D.Λ j := by by_contra hno; exact hφ (D.φ_out j x₀ hno)
  have hx₀Ω : S.ef x₀ ∈ S.Ω j := (D.Λ_sub j hj1 hjn).2 hx₀Λ
  -- `|y − x₀| ⩽ 3a_j`
  have h1 := dist_cubeX S hy
  have h2 : dist (S.ef x₀) (S.ef z) ≤ sp S.L S.k j := by
    rw [WalkFamilies.dist_ef_eq, WalkFamilies.sp_eq_a0 (S := S) j]
    have hd : Blocks.dinf x₀ z ≤ S.L ^ j := Finset.sup_le fun μ _ => (hBase_ne_zero S.Lpos hh μ).le
    have hd' : ((Blocks.dinf x₀ z : ℕ) : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hd
    exact mul_le_mul_of_nonneg_right hd' (a0_pos S).le
  refine ⟨x₀, hx₀Ω, ?_⟩
  calc dist (S.ef y) (S.ef x₀) ≤ dist (S.ef y) (S.ef z) + dist (S.ef z) (S.ef x₀) := dist_triangle _ _ _
    _ ≤ 2 * sp S.L S.k j + sp S.L S.k j := add_le_add h1 (by rw [dist_comm]; exact h2)
    _ = 3 * sp S.L S.k j := by ring

/-- **The sites of `X'` lie in `Ω_{j−1}`** for a pair of the old terms: the pair has a site `x₀ ∈ Λ_j ⊂ Ω_j` within `a_j`
of `z` (`φ_out`, `hBase_ne_zero`), and the separation of `Ω_j` from the complement of `Ω_{j−1}` exceeds `3a_j`. -/
theorem cubeX_sub_omega {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hML : S.L ^ 2 ≤ S.L ^ S.mM)
    (D : OldTermData S n) {j : ℕ} {z : Site (SequenceAverages.N0 S)} (hτ : (OldTerm.pair j z).Mem D)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ DirectAction.cubeX S.L j z) : S.ef y ∈ S.Ω (j - 1) := by
  obtain ⟨x₀, hx₀Ω, h3⟩ := cubeX_near_omega S D hτ hy
  obtain ⟨hj1, hjn, -, -⟩ := hτ
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · rw [show j - 1 = 0 by omega, S.Ω_zero]; trivial
  by_contra hyΩ
  have hj' : j - 1 + 1 = j := by omega
  have hsep := S.sep (j - 1) (by omega) (by omega) ⟨_, hyΩ⟩ ⟨S.ef x₀, by rw [hj']; exact hx₀Ω⟩
  rw [hj'] at hsep
  have hsd := setDist_le (A := (S.Ω (j - 1))ᶜ) (B := S.Ω j) hyΩ hx₀Ω
  -- `3a_j = 3La_{j−1} < RMa_{j−1}`
  have hsp : sp S.L S.k j = (S.L : ℝ) * sp S.L S.k (j - 1) := by
    unfold sp; rw [← mul_assoc, ← pow_succ']; congr 2; omega
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos (j - 1)
  have hRM : 3 * (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL3 : 3 ≤ S.L := S.three_le_L
    have h1 : S.L ≤ S.L ^ 2 := Nat.le_self_pow (by norm_num) S.L
    have : 3 * S.L < S.R * S.L ^ S.mM := by
      calc 3 * S.L < 27 * S.L := by omega
        _ ≤ S.R * S.L ^ S.mM := Nat.mul_le_mul hR (h1.trans hML)
    exact_mod_cast this
  have h4 : 3 * sp S.L S.k j < ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) := by
    rw [hsp, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hRM hspj
  linarith

/-- **The sites of `X'` lie in the support of the step**, which contains the points within `Ma₁` of `Ω₁`. -/
theorem cubeX_sub_support {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hML : S.L ^ 2 ≤ S.L ^ S.mM)
    {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportNear S W)
    (D : OldTermData S n) {j : ℕ} {z : Site (SequenceAverages.N0 S)} (hτ : (OldTerm.pair j z).Mem D)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ DirectAction.cubeX S.L j z) : y ∈ W := by
  have hj1 : 1 ≤ j := hτ.1
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · obtain ⟨x₀, hx₀, h3⟩ := cubeX_near_omega S D hτ hy
    obtain rfl : j = 1 := by omega
    refine hW y (S.ef x₀) hx₀ (h3.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Lattices.sp_pos (k := S.k) S.Lpos 1).le
    have h1 : 3 ≤ S.L ^ S.mM := (S.three_le_L.trans (Nat.le_self_pow (by norm_num) S.L)).trans hML
    exact_mod_cast h1
  · refine hW y (S.ef y) (S.Ω_anti (show 1 ≤ j - 1 by omega) (cubeX_sub_omega S hn hR hML D hτ hy)) ?_
    rw [dist_self]
    exact (gridSide_pos S S.mM 1).le

/-- **The cubes of `π_j` with a site of `X'`**: at most `4⁴`, `X'` lying within `2a_j ⩽ Ma_j` of `z`. -/
theorem card_cells_cubeX_le {j : ℕ} (hjk : j ≤ S.k) (hM2 : 2 ≤ S.L ^ S.mM) (z : Site (SequenceAverages.N0 S))
    (F : Finset (Tor (ellT S.L S.mT)))
    (hF : ∀ c ∈ F, c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j) ∧
      ∃ y ∈ DirectAction.cubeX S.L j z, S.ef y ∈ cell (gridSide S (S.L ^ S.mM) j) c) :
    F.card ≤ 4 ^ 4 := by
  have hs : 0 < gridSide S (S.L ^ S.mM) j := gridSide_pos S S.mM j
  have : NeZero (scaleCells S j) := ⟨by unfold scaleCells; have := S.Lpos; positivity⟩
  have h := card_lat_points_le hs (scale_period S hjk) F {S.ef z} 3 fun c hc => by
    obtain ⟨hcL, y, hy, hyc⟩ := hF c hc
    refine ⟨hcL, S.ef z, Finset.mem_singleton_self _, mem_cell.2 ?_⟩
    have h1 : ‖S.ef y - c‖ ≤ gridSide S (S.L ^ S.mM) j / 2 := mem_cell.1 hyc
    have h2 : ‖S.ef y - S.ef z‖ ≤ 2 * sp S.L S.k j := by rw [← dist_eq_norm]; exact dist_cubeX S hy
    have h3 : 2 * sp S.L S.k j ≤ gridSide S (S.L ^ S.mM) j := by
      have e : gridSide S (S.L ^ S.mM) j = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j := rfl
      rw [e]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM2) (Lattices.sp_pos (k := S.k) S.Lpos j).le
    calc ‖c - S.ef z‖ = ‖(S.ef y - S.ef z) - (S.ef y - c)‖ := by congr 1; abel
      _ ≤ ‖S.ef y - S.ef z‖ + ‖S.ef y - c‖ := norm_sub_le _ _
      _ ≤ 3 * gridSide S (S.L ^ S.mM) j / 2 := by linarith
      _ = ((3 : ℕ) : ℝ) * gridSide S (S.L ^ S.mM) j / 2 := by norm_num
  simpa using h

/-- **The sum over the indices of a pair** (see the module documentation): for a pair `(j, z)` of the old terms and
numbers `t(□) ⩾ 0` which vanish unless `ζ_□` does not vanish at a site of `X'`, and are at most `B` otherwise,
`Σ_□ t(□) ⩽ 4⁴(2(L³ + 3)⁴ + 1)B`. -/
theorem sum_index_pair {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hML : S.L ^ 2 ≤ S.L ^ S.mM) (D : OldTermData S n) {j : ℕ} {z : Site (SequenceAverages.N0 S)}
    (hτ : (OldTerm.pair j z).Mem D) (t : GIdx S n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i, t i ≤ if (∃ y ∈ DirectAction.cubeX S.L j z, zetaSite i y ≠ 0) then B else 0) :
    ∑ i, t i ≤ ((4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ) * B := by
  have hτ' := hτ
  obtain ⟨hj1, hjn, -, -⟩ := hτ'
  have hjk : j ≤ S.k := by omega
  have hM2 : 2 ≤ S.L ^ S.mM := by
    have h3 := S.three_le_L
    have : 2 ≤ S.L ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) S.L)
    exact this.trans hML
  set I := Finset.univ.filter fun i : GIdx S n => ∃ y ∈ DirectAction.cubeX S.L j z, zetaSite i y ≠ 0 with hI
  have hsum : ∑ i, t i ≤ ∑ i ∈ I, B := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : GIdx S n => ∃ y ∈ DirectAction.cubeX S.L j z, zetaSite i y ≠ 0)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : GIdx S n => ¬ ∃ y ∈ DirectAction.cubeX S.L j z,
        zetaSite i y ≠ 0), t i ≤ 0 := Finset.sum_nonpos fun i hi => by
      have := ht i; rw [if_neg (Finset.mem_filter.1 hi).2] at this; exact this
    have h2 : ∑ i ∈ I, t i ≤ ∑ i ∈ I, B := Finset.sum_le_sum fun i hi => by
      have := ht i; rw [if_pos (Finset.mem_filter.1 hi).2] at this; exact this
    linarith
  -- the cubes of `π_j` with a site of `X'`
  set F := ((Finset.univ.filter fun y : Site (SequenceAverages.N0 S) => y ∈ DirectAction.cubeX S.L j z).image
    fun y => Classical.choose (cells_cover (gridSide_pos S S.mM j) (S.ef y))) with hF
  have hFspec : ∀ y : Site (SequenceAverages.N0 S),
      Classical.choose (cells_cover (gridSide_pos S S.mM j) (S.ef y)) ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j) ∧
      S.ef y ∈ cell (gridSide S (S.L ^ S.mM) j) (Classical.choose (cells_cover (gridSide_pos S S.mM j) (S.ef y))) :=
    fun y => Classical.choose_spec (cells_cover (gridSide_pos S S.mM j) (S.ef y))
  have hFcard : F.card ≤ 4 ^ 4 := card_cells_cubeX_le S hjk hM2 z F fun c hc => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨(hFspec y).1, y, (Finset.mem_filter.1 hy).2, (hFspec y).2⟩
  have hIsub : I ⊆ F.biUnion fun c => Finset.univ.filter fun i : GIdx S n =>
      ∃ x, S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c ∧ S.ef x ∈ S.Ω (j - 1) ∧ seqZeta S n i (S.ef x) ≠ 0 := by
    intro i hi
    obtain ⟨y, hy, hyz⟩ := (Finset.mem_filter.1 hi).2
    refine Finset.mem_biUnion.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, y, (hFspec y).2, cubeX_sub_omega S hn hR hML D hτ hy, hyz⟩⟩
  have hcard : I.card ≤ 4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) := by
    refine (Finset.card_le_card hIsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ c ∈ F, (Finset.univ.filter fun i : GIdx S n =>
          ∃ x, S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c ∧ S.ef x ∈ S.Ω (j - 1) ∧ seqZeta S n i (S.ef x) ≠ 0).card
        ≤ ∑ c ∈ F, (2 * (S.L ^ 3 + 3) ^ 4 + 1) := Finset.sum_le_sum fun c hc => by
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hc
          exact card_zeta_cell_le S hn hR hΩ hjn (hFspec y).1
      _ = F.card * (2 * (S.L ^ 3 + 3) ^ 4 + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) := Nat.mul_le_mul_right _ hFcard
  calc ∑ i, t i ≤ ∑ i ∈ I, B := hsum
    _ = (I.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

end RetainedSmallField
end CoreLean
