module

public import CoreLean.TermGeometry2
public import CoreLean.LAIII9

@[expose] public section

/-! # `prop:localised-action`(iii): the indices whose functions do not vanish on a cube

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds": "A cube of `π_j` in
`X` lies in one layer `Ω_i ∖ Ω_{i+1}` of the new sequence, and an index `□ ∈ 𝒢_{l'}` whose function does not vanish at one
of its points has `l' ∈ {i − 1, i}` and a scale of at least `j − 2`, by Lemma `lem:scale-partition`(iii) and the proof of
Lemma `lem:term-geometry`(v); so at most `C_𝒢 ≔ 2(2L² + 3)⁴ + 1` indices have functions which do not vanish on the cube".

* `omega_transfer`: the sites of a cube of `π_j` lie in the same sets `Ω_l`, `j < l ⩽ k` (`Ω_l` is a union of cubes of
  `π_l`, each cube of `π_j` lies in one of them, `cell_sub_cell_of_mem`, and a site lies in one cube of `π_l`,
  `cell_unique`).
* `card_zeta_cube_le`: for a term `τ` of the scale `j` and a cube of `π_j` whose sites lie in `Λ_j`, at most
  `2(2L² + 3)⁴ + 1` indices `□` have `ζ_□ ≠ 0` at a site of the cube. An index `(m, k)` with `ζ ≠ 0` at a site `y` has
  `y ∈ Ω_{m+1}`, `y ∉ Ω_{m+3}` and `|y − corner(k)| < ⅔Ma_m` (`scale_partition_iii`), and `Ma_j ⩽ L²Ma_m`
  (`term_geometry_v`); so its scale `m` is within one of that of any other such index (`omega_transfer`), and its corner is
  within `(⅔ + L²/2)Ma_m` of the centre of the cube, at most `L² + 3` choices per coordinate (`card_coord_near`). -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages StepCubes

variable (S : SeqDom)

/-- **The sites of a cube of `π_j` lie in the same sets `Ω_l`** (see the module documentation). -/
theorem omega_transfer {j l : ℕ} (hjl : j < l) (hlk : l ≤ S.k) {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j)) {x x' : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c) (hx' : S.ef x' ∈ cell (gridSide S (S.L ^ S.mM) j) c)
    (hxl : S.ef x ∈ S.Ω l) : S.ef x' ∈ S.Ω l := by
  obtain ⟨C, hCL, hΩ⟩ := S.cubes l (by omega) hlk
  rw [hΩ] at hxl ⊢
  obtain ⟨c', hc'C, hxc'⟩ := mem_iUnion₂.1 hxl
  have hs : 0 < gridSide S (S.L ^ S.mM) j := gridSide_pos S S.mM j
  have hmj : S.mM + j ≤ S.mT + S.k := by have := S.mM_le; omega
  have hml : S.mM + l ≤ S.mT + S.k := by have := S.mM_le; omega
  have hside : gridSide S (S.L ^ S.mM) l = ((S.L ^ (l - j) : ℕ) : ℝ) * gridSide S (S.L ^ S.mM) j := by
    rw [GridMaps.gridSide_eq_piSide (S := S), GridMaps.gridSide_eq_piSide (S := S), WalkFamilies.piSide_eq (S := S),
      WalkFamilies.piSide_eq (S := S)]
    have e : S.mM + l = (l - j) + (S.mM + j) := by omega
    rw [e, pow_add]
    push_cast
    ring
  have hp := ellT_eq_gridSide S hmj
  have hM : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + j)) := by have := S.Lpos; positivity
  obtain ⟨c₁, hc₁L, hcc₁⟩ := cells_cover (gridSide_pos S S.mM l) c
  have hc₁Lj : c₁ ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j) := lat_subset hside hc₁L
  have hsub : cell (gridSide S (S.L ^ S.mM) j) c ⊆ cell (gridSide S (S.L ^ S.mM) l) c₁ := by
    rw [hside] at hcc₁ ⊢
    exact GridMaps.cell_sub_cell_of_mem hs hM hp S.L_odd.pow hc hc₁Lj hcc₁
  have hc'L : c' ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) l) := hCL hc'C
  have he : c₁ = c' := by
    have h := WalkFamilies.cell_unique (S := S) (m := S.mM) (n := l) hml
      (c := c₁) (c' := c') (x := x) hc₁L hc'L (hsub hx) hxc'
    exact h
  exact mem_iUnion₂.2 ⟨c', hc'C, he ▸ hsub hx'⟩

/-- **The indices whose functions do not vanish at a site of a cube of `π_j`** (see the module documentation). -/
theorem card_zeta_cube_le {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hML : S.L ^ 2 ≤ S.L ^ S.mM) (D : OldTermData S n) (τ : OldTerm S) (hτ : τ.Mem D) {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) τ.scale)) :
    (Finset.univ.filter fun i : GIdx S n => ∃ x, S.ef x ∈ cell (gridSide S (S.L ^ S.mM) τ.scale) c ∧
      S.ef x ∈ D.Λ τ.scale ∧ seqZeta S n i (S.ef x) ≠ 0).card ≤ 2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 := by
  obtain ⟨cζ, -, hTG⟩ := term_geometry_v
  obtain ⟨hj1, hjn⟩ := OldTerm.scale_mem hτ
  set j := τ.scale with hjdef
  set I := Finset.univ.filter fun i : GIdx S n => ∃ x, S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c ∧
      S.ef x ∈ D.Λ j ∧ seqZeta S n i (S.ef x) ≠ 0 with hI
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  -- the facts at a site where the function of a cube does not vanish
  have hfacts : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) (x : Site (SequenceAverages.N0 S)),
      S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c → S.ef x ∈ D.Λ j → seqZeta S n (some ⟨m, k⟩) (S.ef x) ≠ 0 →
      S.ef x ∈ S.Ω ((m : ℕ) + 1) ∧ S.ef x ∉ S.Ω ((m : ℕ) + 3) ∧
        ‖c - cornerPt S m k.1‖ < (2 / 3 + (S.L : ℝ) ^ 2 / 2) * stepSide S m := by
    intro m k x hxc hxΛ hz
    obtain ⟨h1, h2, -, h4⟩ := scale_partition_iii hn hR hΩ m k hz
    have hin : S.ef x ∈ S.Ω ((m : ℕ) + 1) := by
      by_contra hno
      have := h2 _ hno
      rw [sub_self, norm_zero] at this
      linarith [stepSide_pos S m]
    refine ⟨hin, h4, ?_⟩
    have hsc := (hTG S n hn hR hΩ hML D τ hτ (some ⟨m, k⟩) ⟨x, hxΛ, hz⟩).1
    have hcell : ‖S.ef x - c‖ ≤ gridSide S (S.L ^ S.mM) j / 2 := mem_cell.1 hxc
    have hside : gridSide S (S.L ^ S.mM) j ≤ (S.L : ℝ) ^ 2 * stepSide S m := by
      have e : gridSide S (S.L ^ S.mM) j = (S.L : ℝ) ^ S.mM * sp S.L S.k j := by unfold gridSide; push_cast; ring
      have hM : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
      have h3 : sp S.L S.k j ≤ (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM * stepSide S m := hsc
      rw [e]
      calc (S.L : ℝ) ^ S.mM * sp S.L S.k j ≤ (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM * stepSide S m) :=
            mul_le_mul_of_nonneg_left h3 hM.le
        _ = (S.L : ℝ) ^ 2 * stepSide S m := by field_simp
    calc ‖c - cornerPt S m k.1‖ = ‖(S.ef x - cornerPt S m k.1) - (S.ef x - c)‖ := by congr 1; abel
      _ ≤ ‖S.ef x - cornerPt S m k.1‖ + ‖S.ef x - c‖ := norm_sub_le _ _
      _ < 2 / 3 * stepSide S m + (S.L : ℝ) ^ 2 * stepSide S m / 2 := by linarith
      _ = (2 / 3 + (S.L : ℝ) ^ 2 / 2) * stepSide S m := by ring
  -- the transfer of `Ω_{m+1}` between two sites of the cube
  have htr : ∀ (m : ℕ) (x x' : Site (SequenceAverages.N0 S)), m ≤ n →
      S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c → S.ef x' ∈ cell (gridSide S (S.L ^ S.mM) j) c →
      S.ef x' ∈ D.Λ j → S.ef x ∈ S.Ω (m + 1) → S.ef x' ∈ S.Ω (m + 1) := by
    intro m x x' hm hx hx' hx'Λ hxm
    rcases Nat.lt_or_ge j (m + 1) with hlt | hge
    · exact omega_transfer S hlt (by omega) hc hx hx' hxm
    · exact S.Ω_anti hge ((D.Λ_sub j hj1 hjn).2 hx'Λ)
  -- the corners near the centre, scale by scale
  set Kset : ∀ m : Fin (n + 1), Finset {k : Fin 4 → Fin (stepQ S m) // IsGood S m k} := fun m =>
    Finset.univ.filter fun k => ‖c - cornerPt S m k.1‖ < (2 / 3 + (S.L : ℝ) ^ 2 / 2) * stepSide S m with hKset
  have hKcard : ∀ m : Fin (n + 1), (Kset m).card ≤ (2 * S.L ^ 2 + 3) ^ 4 := by
    intro m
    have hmk : (m : ℕ) ≤ S.k := by omega
    have hq : 0 < stepQ S m := by unfold stepQ; have := S.Lpos; positivity
    have hp := ellT_eq_stepQ S hmk
    have hs := stepSide_pos S m
    have hsub : (Kset m).map (Function.Embedding.subtype _) ⊆ Fintype.piFinset fun ν => Finset.univ.filter
        fun t : Fin (stepQ S m) => dist (((stepSide S m * (((t : ℕ) : ℝ) + 1 / 2) : ℝ)) : AddCircle (ellT S.L S.mT))
          (c ν) < (2 / 3 + (S.L : ℝ) ^ 2 / 2) * stepSide S m := by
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
      (B := S.L ^ 2 + 2) (by push_cast; linarith)).trans ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (by omega) 4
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
    obtain ⟨x₀, hx₀c, hx₀Λ, hx₀z⟩ := (Finset.mem_filter.1 hk₀).2
    obtain ⟨hx₀in, hx₀out, -⟩ := hfacts m₀ k₀ x₀ hx₀c hx₀Λ hx₀z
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
        · obtain ⟨x, hxc, hxΛ, hxz⟩ := (Finset.mem_filter.1 hi).2
          obtain ⟨hxin, hxout, -⟩ := hfacts m k x hxc hxΛ hxz
          have h1 : (m₀ : ℕ) ≤ m := hmin m k hi
          have h2 : S.ef x₀ ∈ S.Ω ((m : ℕ) + 1) := htr m x x₀ (by omega) hxc hx₀c hx₀Λ hxin
          have h3 : (m : ℕ) ≤ (m₀ : ℕ) + 1 := by
            by_contra hlt
            exact hx₀out (S.Ω_anti (by omega) h2)
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          show ((m : ℕ) = m₀ ∨ (m : ℕ) = (m₀ : ℕ) + 1)
          omega
        · obtain ⟨x, hxc, hxΛ, hxz⟩ := (Finset.mem_filter.1 hi).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfacts m k x hxc hxΛ hxz).2.2⟩
    refine (Finset.card_le_card hIsub).trans ((Finset.card_insert_le _ _).trans ?_)
    rw [Finset.card_map, Finset.card_sigma]
    have hsum : ∑ m ∈ Ms, (Kset m).card ≤ Ms.card * (2 * S.L ^ 2 + 3) ^ 4 := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun m _ => hKcard m
    have := Nat.mul_le_mul_right ((2 * S.L ^ 2 + 3) ^ 4) hMcard
    omega
  · push Not at hex
    have hIsub : I ⊆ {none} := by
      intro i hi
      rcases i with _ | ⟨m, k⟩
      · exact Finset.mem_singleton_self _
      · exact absurd hi (hex m k)
    exact (Finset.card_le_card hIsub).trans (by simp)

end RetainedSmallField
end CoreLean
