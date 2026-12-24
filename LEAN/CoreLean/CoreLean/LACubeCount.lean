module

public import CoreLean.RemCountTerms
public import CoreLean.DomainSum
public import CoreLean.NearActionField
public import CoreLean.CubeGeometry
public import CoreLean.LACubeTerms
public import CoreLean.GridCellBase
public import CoreLean.GridCells

@[expose] public section

/-! # The cube `□^{∼4}` as a union of cubes of `π_m`

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "`□^{∼4}` contains at most
`(11M/h_j)⁴` points of `T^{(j)}`".

The cube `□^{∼4}` of a cube `k` at scale `m` is the cube of the radius `5s`, `s = Ma_m`, about the corner
`y_□ = s(k + ½)` (`mem_tilde_iff`); it is covered by the `10⁴` cubes of `π_m` about the lattice points
`s(k + i − 4)`, `i ∈ {0, …, 9}⁴` (`cube4_sub_cells`): a coordinate `t ∈ [−5s, 5s]` of `w − y_□` lies within `s/2` of
`s(i − 9/2)` for some `i ∈ {0, …, 9}` (`exists_index_near`).
Hence `□^{∼4}` contains at most `10⁴(ML^{m−j})⁴` sites of the layer `j` (`card_sites_cube4`, by `card_sites_cells`).
* `exists_index_near`, `cube4Centre`, `cube4_sub_cells`, `stepSide_eq_pow_sp`, `card_sites_cube4`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes RetainedVariational

/-- **A number of `[−5s, 5s]` lies within `s/2` of `s(i − 9/2)` for some `i ∈ {0, …, 9}`.** -/
theorem exists_index_near {s t : ℝ} (hs : 0 < s) (ht : |t| ≤ 5 * s) :
    ∃ i : Fin 10, |t - s * ((i : ℕ) - 9 / 2 : ℝ)| ≤ s / 2 := by
  -- `i = min(⌊t/s + 5⌋, 9)`
  set u := t / s + 5 with hu
  have hu0 : 0 ≤ u := by
    rw [hu]
    have : -5 ≤ t / s := by rw [le_div_iff₀ hs]; linarith [neg_abs_le t]
    linarith
  have hu10 : u ≤ 10 := by
    rw [hu]
    have : t / s ≤ 5 := by rw [div_le_iff₀ hs]; linarith [le_abs_self t]
    linarith
  set i0 := min (Nat.floor u) 9 with hi0
  have hi0lt : i0 < 10 := by omega
  refine ⟨⟨i0, hi0lt⟩, ?_⟩
  simp only
  have hfl := Nat.floor_le hu0
  have hlt := Nat.lt_floor_add_one u
  have e : t - s * ((i0 : ℝ) - 9 / 2) = s * (u - i0 - 1 / 2) := by rw [hu]; field_simp; ring
  rw [e, abs_mul, abs_of_pos hs]
  have : |u - i0 - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    by_cases h9 : Nat.floor u ≤ 9
    · have hi : i0 = Nat.floor u := min_eq_left h9
      rw [hi]
      constructor <;> linarith
    · push Not at h9
      have hi : i0 = 9 := min_eq_right h9.le
      rw [hi]
      have : (10 : ℝ) ≤ Nat.floor u := by exact_mod_cast h9
      push_cast
      constructor <;> linarith
  nlinarith

variable (S : SeqDom)

/-- The lattice point `s(k + i − 4)` of `π_m`, `i ∈ {0, …, 9}⁴`. -/
def cube4Centre (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) (i : Fin 4 → Fin 10) : Tor (ellT S.L S.mT) :=
  fun ν => ((stepSide S m * (((k ν : ℕ) : ℝ) + ((i ν : ℕ) : ℝ) - 4) : ℝ) : AddCircle (ellT S.L S.mT))

theorem cube4Centre_lat (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) (i : Fin 4 → Fin 10) :
    cube4Centre S m k i ∈ Lat (ellT S.L S.mT) (stepSide S m) := fun ν =>
  ⟨((k ν : ℕ) : ℤ) + ((i ν : ℕ) : ℤ) - 4, by simp only [cube4Centre]; push_cast; ring_nf⟩

/-- **`□^{∼4}` is covered by the `10⁴` cubes of `π_m` about the points `cube4Centre`.** -/
theorem cube4_sub_cells {m : ℕ} (hm : m ≤ S.k) (k : Fin 4 → Fin (stepQ S m)) :
    cube4 S m k ⊆ ⋃ i : Fin 4 → Fin 10, cell (stepSide S m) (cube4Centre S m k i) := by
  intro w hw
  have hs := stepSide_pos S m
  have hw5 : ‖w - cornerPt S m k‖ ≤ 5 * stepSide S m := by
    have := (mem_tilde_iff hm k 4).1 hw
    push_cast at this
    linarith
  -- for each coordinate a representative of `w − y_□` and an index
  have hcoord : ∀ ν, ∃ i : Fin 10, ‖(w - cube4Centre S m k (fun _ => i)) ν‖ ≤ stepSide S m / 2 := fun ν => by
    obtain ⟨v, hv, hvn⟩ := exists_rep ((w - cornerPt S m k) ν)
    have hv5 : |v| ≤ 5 * stepSide S m := by
      rw [hvn]; exact (norm_le_pi_norm (w - cornerPt S m k) ν).trans hw5
    obtain ⟨i, hi⟩ := exists_index_near hs hv5
    refine ⟨i, ?_⟩
    have e : (w - cube4Centre S m k (fun _ => i)) ν =
        (((v - stepSide S m * (((i : ℕ) : ℝ) - 9 / 2)) : ℝ) : AddCircle (ellT S.L S.mT)) := by
      have e1 : w ν = (w - cornerPt S m k) ν + cornerPt S m k ν := by simp
      rw [Pi.sub_apply, e1, hv]
      simp only [cornerPt, cube4Centre]
      rw [← AddCircle.coe_add, ← AddCircle.coe_sub]
      congr 1
      ring
    rw [e]
    exact (norm_coe_le _).trans hi
  choose i hi using hcoord
  refine Set.mem_iUnion.2 ⟨i, mem_cell.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_)⟩
  have h := hi ν
  have e : (w - cube4Centre S m k i) ν = (w - cube4Centre S m k (fun _ => i ν)) ν := rfl
  rw [e]
  exact h

/-- `stepSide S m = L^{m_M + m − j}a_j` for `j ≤ m`. -/
theorem stepSide_eq_pow_sp {m j : ℕ} (hjm : j ≤ m) :
    stepSide S m = ((S.L ^ (S.mM + (m - j)) : ℕ) : ℝ) * sp S.L S.k j := by
  unfold stepSide
  rw [WalkFamilies.sp_eq_a0 m, WalkFamilies.sp_eq_a0 j]
  push_cast
  rw [show m = j + (m - j) by omega, pow_add, pow_add, show j + (m - j) - j = m - j by omega]
  ring

open Classical in
/-- **`□^{∼4}` contains at most `10⁴(M L^{m−j})⁴` points of `T^{(j)}`**, counted as sites of the layer `j`. -/
theorem card_sites_cube4 {m j : ℕ} (hjm : j ≤ m) (hm : S.mM + m ≤ S.mT + S.k) (hmk : m ≤ S.k)
    (k : Fin 4 → Fin (stepQ S m)) :
    (Finset.univ.filter fun z : Site (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k j) =>
      RetainedGauge.levelPoint S j z ∈ cube4 S m k).card ≤ 10 ^ 4 * (S.L ^ (S.mM + (m - j))) ^ 4 := by
  set Y : Finset (Tor (ellT S.L S.mT)) := Finset.univ.image (cube4Centre S m k) with hY
  have hYc : Y.card ≤ 10 ^ 4 := by
    refine (Finset.card_image_le).trans ?_
    simp
  have hYlat : ∀ c ∈ Y, c ∈ Lat (ellT S.L S.mT) (((S.L ^ (S.mM + (m - j)) : ℕ) : ℝ) * sp S.L S.k j) := by
    intro c hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    rw [← stepSide_eq_pow_sp S hjm]
    exact cube4Centre_lat S m k i
  have hcount := RetainedUnit.card_sites_cells S (m := S.mM + (m - j)) (n := j) (by omega) (by omega) Y hYlat
  refine le_trans (Finset.card_le_card fun z hz => ?_) (hcount.trans (Nat.mul_le_mul_right _ hYc))
  have hz' := (Finset.mem_filter.1 hz).2
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (cube4_sub_cells S hmk k hz')
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Set.mem_iUnion₂.2 ⟨cube4Centre S m k i,
    Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩), ?_⟩⟩
  rw [← stepSide_eq_pow_sp S hjm]
  exact hi

open Classical in
/-- **The sum of `e^{−κd_j(X)}` over pairs `(X, z)`, `z ∈ X ∈ 𝐃_j`, `d_j(X) ≥ D`, with the points `z` in a finite set
`Z`** is at most `#Z·2⁸(2^{6·2^{10}} + 1)e^{−(κ − κ_c)D}` (`domain_sum_tail` at every point), for
`κ ≥ κ_c = 2⁹(6 log 2 + 1)`. -/
theorem sum_pairs_le {j : ℕ} (hj : j ≤ S.k) {κ : ℝ} (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ) (D : ℝ)
    (P : Finset (Set (Tor (ellT S.L S.mT)) × Tor (ellT S.L S.mT))) (Z : Finset (Tor (ellT S.L S.mT)))
    (hP : ∀ p ∈ P, IsLocDomain S j p.1 ∧ p.2 ∈ p.1 ∧ p.2 ∈ Z ∧ D ≤ linearSize S j p.1) :
    ∑ p ∈ P, Real.exp (-κ * linearSize S j p.1) ≤
      Z.card * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (-(κ - 2 ^ 9 * (6 * Real.log 2 + 1)) * D)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Z) fun p hp => (hP p hp).2.2.1]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  -- the fibre over `z` injects into the domains containing `z` with `d_j ≥ D`
  have hinj : Set.InjOn Prod.fst (↑(P.filter fun p => p.2 = z) :
      Set (Set (Tor (ellT S.L S.mT)) × Tor (ellT S.L S.mT))) := fun p hp p' hp' he => by
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp')).2
    exact Prod.ext he (h1.trans h2.symm)
  rw [← Finset.sum_image (f := fun X => Real.exp (-κ * linearSize S j X)) hinj]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := (polDomains S hj z).filter fun X => D ≤ linearSize S j X) ?_
    fun _ _ _ => (Real.exp_pos _).le) (domain_sum_tail S hj hκ z D)
  intro X hX
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hX
  obtain ⟨hpP, hpz⟩ := Finset.mem_filter.1 hp
  obtain ⟨hl, hm, -, hD⟩ := hP p hpP
  exact Finset.mem_filter.2 ⟨(mem_polDomains S hj z p.1).2 ⟨hl, hpz ▸ hm⟩, hD⟩

/-- The pair `(X, z)` of a term `(j, X, z)`, and `none` for an action term. -/
def OldTerm.triplePair : OldTerm S → Option (Set (Tor (ellT S.L S.mT)) × Tor (ellT S.L S.mT))
  | .triple _ X z => some (X, z)
  | .pair _ _ => none

/-- The site of an action term `(j, z)`, and `none` for a term. -/
def OldTerm.pairSite : OldTerm S → Option (Site (SequenceAverages.N0 S))
  | .triple _ _ _ => none
  | .pair _ z => some z

open Classical in
/-- **A sum over terms of `𝒯` of the scale `j`**, each term `(j, X, z)` bounded by `K₁e^{−κd_j(X)}` with `z ∈ X ∈ 𝐃_j`,
`z ∈ Z`, `d_j(X) ≥ D`, and each action term `(j, z)` by `K₂` with `z ∈ Zs`: the sum is at most
`K₁#Z·2⁸(2^{6·2^{10}} + 1)e^{−(κ − κ_c)D} + K₂#Zs`. -/
theorem sum_oldTerms_le {j : ℕ} (hj : j ≤ S.k) {κ : ℝ} (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ) (D : ℝ)
    (P : Finset (OldTerm S)) (Z : Finset (Tor (ellT S.L S.mT))) (Zs : Finset (Site (SequenceAverages.N0 S)))
    (f : OldTerm S → ℝ) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hscale : ∀ τ ∈ P, τ.scale = j)
    (htri : ∀ X z, OldTerm.triple j X z ∈ P → IsLocDomain S j X ∧ z ∈ X ∧ z ∈ Z ∧ D ≤ linearSize S j X ∧
      f (.triple j X z) ≤ K₁ * Real.exp (-κ * linearSize S j X))
    (hpair : ∀ z, OldTerm.pair j z ∈ P → z ∈ Zs ∧ f (.pair j z) ≤ K₂) :
    ∑ τ ∈ P, f τ ≤ K₁ * (Z.card * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) *
      Real.exp (-(κ - 2 ^ 9 * (6 * Real.log 2 + 1)) * D))) + K₂ * Zs.card := by
  -- split into the terms and the action terms
  rw [← Finset.sum_filter_add_sum_filter_not P (fun τ => τ.triplePair.isSome)]
  refine add_le_add ?_ ?_
  · -- the terms: through their pairs `(X, z)`
    set Pt := P.filter fun τ => τ.triplePair.isSome with hPt
    have hinj : Set.InjOn (fun τ : OldTerm S => τ.triplePair.getD (∅, 0)) (Pt : Set (OldTerm S)) := by
      intro τ hτ τ' hτ' he
      obtain ⟨hτP, hτs⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hτ)
      obtain ⟨hτP', hτs'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hτ')
      rcases τ with ⟨j1, X1, z1⟩ | ⟨j1, z1⟩ <;> rcases τ' with ⟨j2, X2, z2⟩ | ⟨j2, z2⟩ <;>
        simp_all [OldTerm.triplePair, OldTerm.scale]
      have h1 := hscale _ hτP
      have h2 := hscale _ hτP'
      simp only [OldTerm.scale] at h1 h2
      omega
    have hle : ∑ τ ∈ Pt, f τ ≤ ∑ τ ∈ Pt, K₁ * Real.exp (-κ * linearSize S j (τ.triplePair.getD (∅, 0)).1) := by
      refine Finset.sum_le_sum fun τ hτ => ?_
      obtain ⟨hτP, hτs⟩ := Finset.mem_filter.1 hτ
      rcases τ with ⟨j1, X1, z1⟩ | ⟨j1, z1⟩
      · have h1 := hscale _ hτP
        simp only [OldTerm.scale] at h1
        subst h1
        exact (htri X1 z1 hτP).2.2.2.2
      · simp [OldTerm.triplePair] at hτs
    refine hle.trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_image (f := fun p : Set (Tor (ellT S.L S.mT)) × Tor (ellT S.L S.mT) =>
      Real.exp (-κ * linearSize S j p.1)) hinj]
    refine mul_le_mul_of_nonneg_left (sum_pairs_le S hj hκ D _ Z fun p hp => ?_) hK₁
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hτP, hτs⟩ := Finset.mem_filter.1 hτ
    rcases τ with ⟨j1, X1, z1⟩ | ⟨j1, z1⟩
    · have h1 := hscale _ hτP
      simp only [OldTerm.scale] at h1
      subst h1
      obtain ⟨hl, hm, hz, hD, -⟩ := htri X1 z1 hτP
      exact ⟨hl, hm, hz, hD⟩
    · simp [OldTerm.triplePair] at hτs
  · -- the action terms: through their sites
    set Pp := P.filter fun τ => ¬ τ.triplePair.isSome with hPp
    have hinj : Set.InjOn (fun τ : OldTerm S => τ.pairSite.getD 0) (Pp : Set (OldTerm S)) := by
      intro τ hτ τ' hτ' he
      obtain ⟨hτP, hτs⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hτ)
      obtain ⟨hτP', hτs'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hτ')
      rcases τ with ⟨j1, X1, z1⟩ | ⟨j1, z1⟩ <;> rcases τ' with ⟨j2, X2, z2⟩ | ⟨j2, z2⟩ <;>
        simp_all [OldTerm.triplePair, OldTerm.pairSite, OldTerm.scale]
      have h1 := hscale _ hτP
      have h2 := hscale _ hτP'
      simp only [OldTerm.scale] at h1 h2
      omega
    have hle : ∑ τ ∈ Pp, f τ ≤ ∑ τ ∈ Pp, K₂ := by
      refine Finset.sum_le_sum fun τ hτ => ?_
      obtain ⟨hτP, hτs⟩ := Finset.mem_filter.1 hτ
      rcases τ with ⟨j1, X1, z1⟩ | ⟨j1, z1⟩
      · simp [OldTerm.triplePair] at hτs
      · have h1 := hscale _ hτP
        simp only [OldTerm.scale] at h1
        subst h1
        exact (hpair z1 hτP).2
    refine hle.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK₂
    have hcard : Pp.card ≤ Zs.card := by
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun z hz => ?_
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨hτP, hτs⟩ := Finset.mem_filter.1 hτ
      rcases τ with ⟨j1, X1, z1⟩ | ⟨j1, z1⟩
      · simp [OldTerm.triplePair] at hτs
      · have h1 := hscale _ hτP
        simp only [OldTerm.scale] at h1
        subst h1
        exact (hpair z1 hτP).1
    exact_mod_cast hcard

open Classical in
/-- **The points of `T^{(j)}` in `□^{∼4}`**, as the images of the sites of the layer `j`. -/
def cube4Points (j m : ℕ) (k : Fin 4 → Fin (stepQ S m)) : Finset (Tor (ellT S.L S.mT)) :=
  (Finset.univ.filter fun y : Site (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k j) =>
    RetainedGauge.levelPoint S j y ∈ cube4 S m k).image (RetainedGauge.levelPoint S j)

theorem mem_cube4Points {j m : ℕ} (hj : j ≤ S.k) (k : Fin 4 → Fin (stepQ S m)) {z : Tor (ellT S.L S.mT)}
    (hz : z ∈ S.TL j) (hz4 : z ∈ cube4 S m k) : z ∈ cube4Points S j m k := by
  classical
  have e := RetainedGauge.levelPoint_crd S hj hz
  refine Finset.mem_image.2 ⟨crd S j z, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e⟩
  rw [e]; exact hz4

theorem card_cube4Points {m j : ℕ} (hjm : j ≤ m) (hm : S.mM + m ≤ S.mT + S.k) (hmk : m ≤ S.k)
    (k : Fin 4 → Fin (stepQ S m)) : (cube4Points S j m k).card ≤ 10 ^ 4 * (S.L ^ (S.mM + (m - j))) ^ 4 :=
  Finset.card_image_le.trans (card_sites_cube4 S hjm hm hmk k)

open Classical in
/-- **The sites `z` of the action terms of the scale `j` in `□^{∼4}`**: `z` on the lattice of the scale `j`,
`z ∈ □^{∼4}`. -/
def cube4Sites (j m : ℕ) (k : Fin 4 → Fin (stepQ S m)) : Finset (Site (SequenceAverages.N0 S)) :=
  Finset.univ.filter fun z => Blocks.InLat S.L j z ∧ S.ef z ∈ cube4 S m k

theorem card_cube4Sites {j m : ℕ} (hj : j ≤ S.k) (k : Fin 4 → Fin (stepQ S m)) :
    (cube4Sites S j m k).card ≤ (cube4Points S j m k).card := by
  classical
  rw [← Finset.card_image_of_injective _ (fun x y h => GridMaps.ef_inj h)]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨-, hlat, hz4⟩ := Finset.mem_filter.1 hz
  exact mem_cube4Points S hj k (S.ef_mem_TL_of hlat) hz4

/-- **The coordinate of the offset of a site by `d e_ν`**: `ef(d e_ν)_ν = da₀` on the torus. -/
theorem ef_single_coord (d : ℤ) (ν : Fin 4) :
    S.ef (Pi.single ν ((d : ZMod (SequenceAverages.N0 S)))) ν =
      (((d : ℝ) * a0 S : ℝ) : AddCircle (ellT S.L S.mT)) := by
  rw [GridMaps.ef_apply, Pi.single_eq_same, ZMod.val_intCast]
  have hell : ellT S.L S.mT = (SequenceAverages.N0 S : ℝ) * eta S.L S.k :=
    ellT_eq_N S.Lpos (SequenceAverages.N0_eq S)
  have e : (((d % (SequenceAverages.N0 S : ℤ) : ℤ) : ℝ) * eta S.L S.k) =
      (d : ℝ) * eta S.L S.k - ((d / (SequenceAverages.N0 S : ℤ) : ℤ) : ℝ) * ellT S.L S.mT := by
    rw [hell, Int.emod_def]; push_cast; ring
  rw [e, AddCircle.coe_sub, coe_int_mul_period, sub_zero]

/-- **The closed cube of the side `2a_j` about `z ∈ 𝒵_□` lies in `□^{∼2}`**, for `j ≥ 1` and a cube small against the
torus: the support sites `z ± (L^j − 1)e_ν` lie in `□^{∼2}`, the faces of `□^{∼2}` lie at half-integer multiples of
`a_j` from `z` (`latC_sub_corner`), so the support reaches within `a_j/2` of a face only if `z` lies at least `3a_j/2`
inside. -/
theorem pairSet_sub_cube2 {m j : ℕ} (hm : m ≤ S.k) (hj1 : 1 ≤ j) (hjm : j ≤ m) (k : Fin 4 → Fin (stepQ S m))
    (hsmall : 3 * stepSide S m + sp S.L S.k j ≤ ellT S.L S.mT / 2) {z : Site (SequenceAverages.N0 S)}
    (hz : z ∈ zBox S m k j) : (OldTerm.pair (S := S) j z).set ⊆ cube2 S m k := by
  classical
  obtain ⟨-, hlat, hsupp⟩ := Finset.mem_filter.1 hz
  have h2 : cube2 S m k = cell (2 * (((1 + 2 : ℕ) : ℝ) * stepSide S m)) (cornerPt S m k) := tildeIter_stepCube S hm k 2
  have hs := stepSide_pos S m
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have ha0 := a0_pos S
  have hjk : j ≤ S.k := hjm.trans hm
  have hp := ellT_eq S.Lpos hjk (m := S.mT)
  have hMj : 0 < 2 * S.L ^ (S.mT + (S.k - j)) := by have := S.Lpos; positivity
  have hss := stepSide_eq_pow_sp S (m := m) (j := j) hjm
  have hodd : Odd (S.L ^ (S.mM + (m - j))) := S.L_odd.pow
  obtain ⟨q, hq⟩ := hodd
  have hq' : ((S.L ^ (S.mM + (m - j)) : ℕ) : ℝ) = 2 * q + 1 := by exact_mod_cast hq
  have hzT : S.ef z ∈ S.TL j := S.ef_mem_TL_of hlat
  have hcorner : ∀ ν, CubeGeometry.IsCornerC (ellT S.L S.mT) (sp S.L S.k j) (cornerPt S m k ν) := fun ν => by
    refine ⟨((k ν : ℕ) : ℤ) * (2 * q + 1) + q + 1, ?_⟩
    simp only [cornerPt]
    rw [hss, hq', ← AddCircle.coe_add]
    congr 1
    push_cast
    ring
  have hLj : 3 * a0 S ≤ sp S.L S.k j := by
    rw [WalkFamilies.sp_eq_a0 j]
    have : (3 : ℝ) ≤ (S.L : ℝ) ^ j := by
      have h3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
      calc (3 : ℝ) ≤ S.L := h3
        _ = (S.L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (S.L : ℝ) ^ j := pow_le_pow_right₀ (by linarith) hj1
    nlinarith
  intro w hw
  rw [h2, mem_cell]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
  obtain ⟨m₀, hm₀, hm₀n⟩ := CubeGeometry.latC_sub_corner hspj hp (hzT ν) (hcorner ν)
  set v : ℝ := ((m₀ : ℝ) + 1 / 2) * sp S.L S.k j with hv
  have hvn : |v| = |(m₀ : ℝ) + 1 / 2| * sp S.L S.k j := by rw [hv, abs_mul, abs_of_pos hspj]
  have hz2 : S.ef z ∈ cube2 S m k := hsupp z (by rw [hBase_self]; exact one_ne_zero)
  rw [h2, mem_cell] at hz2
  have hv3 : |v| ≤ 3 * stepSide S m := by
    rw [hvn, ← hm₀n]
    have := (norm_le_pi_norm (S.ef z - cornerPt S m k) ν).trans hz2
    rw [Pi.sub_apply] at this
    push_cast at this
    linarith
  set δ : ℝ := sp S.L S.k j - a0 S with hδ
  have hsite : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ‖(((v + σ * δ : ℝ)) : AddCircle (ellT S.L S.mT))‖ ≤ 3 * stepSide S m := by
    intro σ hσ
    set d : ℤ := σ * ((S.L ^ j : ℕ) - 1 : ℤ) with hd
    set x : Site (SequenceAverages.N0 S) := z + Pi.single ν ((d : ZMod (SequenceAverages.N0 S))) with hx
    have hxz : hBase S.L j z x ≠ 0 := by
      unfold hBase
      refine Finset.prod_ne_zero_iff.2 fun μ _ => ?_
      have e : x μ - z μ = (Pi.single ν ((d : ZMod (SequenceAverages.N0 S))) : Site _) μ := by
        rw [hx]; simp
      rw [e]
      by_cases hμ : μ = ν
      · subst hμ
        rw [Pi.single_eq_same]
        have hc := Blocks.cd_intCast_le (N := SequenceAverages.N0 S) d
        have hLj1 : 1 ≤ S.L ^ j := Nat.one_le_pow _ _ S.Lpos
        have e1 : ((S.L ^ j : ℕ) : ℤ) - 1 = ((S.L ^ j - 1 : ℕ) : ℤ) := by
          rw [Nat.cast_sub hLj1]; push_cast; ring
        have hdn : d.natAbs = S.L ^ j - 1 := by
          rw [hd, Int.natAbs_mul, e1, Int.natAbs_natCast]
          rcases hσ with h | h <;> subst h <;> simp
        have hlt : (Blocks.cd ((d : ZMod (SequenceAverages.N0 S))) : ℝ) < (S.L : ℝ) ^ j := by
          have : Blocks.cd ((d : ZMod (SequenceAverages.N0 S))) < S.L ^ j := by omega
          exact_mod_cast this
        have hLjpos : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
        refine ne_of_gt (lt_max_of_lt_left ?_)
        rw [sub_pos, div_lt_one hLjpos]
        exact hlt
      · rw [Pi.single_eq_of_ne hμ, Blocks.cd_zero]
        simp
    have hx2 := hsupp x hxz
    rw [h2, mem_cell] at hx2
    have hxν := (norm_le_pi_norm (S.ef x - cornerPt S m k) ν).trans hx2
    have e : (S.ef x - cornerPt S m k) ν = (((v + σ * δ : ℝ)) : AddCircle (ellT S.L S.mT)) := by
      have e1 : (S.ef x - cornerPt S m k) ν = (S.ef z - cornerPt S m k) ν +
          S.ef (Pi.single ν ((d : ZMod (SequenceAverages.N0 S)))) ν := by
        rw [hx, SFBounds.ef_add]; simp only [Pi.sub_apply, Pi.add_apply]; abel
      rw [e1, Pi.sub_apply, hm₀, ef_single_coord, ← AddCircle.coe_add]
      congr 1
      rw [hv, hδ, hd, WalkFamilies.sp_eq_a0 j]
      push_cast
      ring
    rw [e] at hxν
    push_cast at hxν
    linarith
  have hnorm : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ‖(((v + σ * δ : ℝ)) : AddCircle (ellT S.L S.mT))‖ = |v + σ * δ| := fun σ hσ => by
    have hp0 : 0 < ellT S.L S.mT := by rw [hp]; positivity
    rw [AddCircle.norm_coe_eq_abs_iff (ellT S.L S.mT) hp0.ne', abs_of_pos hp0]
    have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
    have hb : |v + σ * δ| ≤ |v| + δ := by
      rcases hσ with h | h <;> subst h
      · simpa [abs_of_nonneg hδ0] using abs_add_le v δ
      · have := abs_sub v δ
        simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg]
        linarith [abs_of_nonneg hδ0]
    linarith
  have hb : |v| + δ ≤ 3 * stepSide S m := by
    have h1 := hsite 1 (Or.inl rfl)
    have h2' := hsite (-1) (Or.inr rfl)
    rw [hnorm 1 (Or.inl rfl)] at h1
    rw [hnorm (-1) (Or.inr rfl)] at h2'
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at h1 h2'
    rcases le_total 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0]
      have := (le_abs_self (v + δ)).trans h1
      linarith
    · rw [abs_of_nonpos hv0]
      have := (neg_le_abs (v + -δ)).trans h2'
      linarith
  have hhalf : |v| + sp S.L S.k j ≤ 3 * stepSide S m := by
    rw [hvn, hss, hq']
    rw [hvn, hss, hq', hδ] at hb
    have hb' : (|(m₀ : ℝ) + 1 / 2| + 1) * sp S.L S.k j ≤ 3 * (2 * q + 1) * sp S.L S.k j + a0 S := by linarith
    have hr : (|(m₀ : ℝ) + 1 / 2| + 1) < 3 * (2 * q + 1) + 1 / 2 := by
      by_contra hc
      push Not at hc
      have : (3 * (2 * (q : ℝ) + 1) + 1 / 2) * sp S.L S.k j ≤ (|(m₀ : ℝ) + 1 / 2| + 1) * sp S.L S.k j :=
        mul_le_mul_of_nonneg_right hc hspj.le
      nlinarith
    have hint : |2 * m₀ + 1| + 2 ≤ 6 * (2 * q + 1) - 1 := by
      have hr2 : |(2 * (m₀ : ℝ) + 1)| + 2 < 6 * (2 * (q : ℝ) + 1) + 1 := by
        rw [show 2 * (m₀ : ℝ) + 1 = 2 * ((m₀ : ℝ) + 1 / 2) by ring, abs_mul, abs_two]
        linarith
      have hr' : ((|2 * m₀ + 1| + 2 : ℤ) : ℝ) < ((6 * (2 * q + 1) + 1 : ℤ) : ℝ) := by push_cast; exact hr2
      have hr'' : |2 * m₀ + 1| + 2 < 6 * (2 * q + 1) + 1 := by exact_mod_cast hr'
      have hodd' : Odd (|2 * m₀ + 1|) := by
        rcases abs_choice (2 * m₀ + 1) with h | h <;> rw [h]
        · exact ⟨m₀, rfl⟩
        · exact ⟨-m₀ - 1, by ring⟩
      obtain ⟨t, ht⟩ := hodd'
      omega
    have hint' : |(m₀ : ℝ) + 1 / 2| + 1 ≤ 3 * (2 * q + 1) - 1 / 2 := by
      have : ((|2 * m₀ + 1| + 2 : ℤ) : ℝ) ≤ ((6 * (2 * q + 1) - 1 : ℤ) : ℝ) := by exact_mod_cast hint
      push_cast at this
      rw [show 2 * (m₀ : ℝ) + 1 = 2 * ((m₀ : ℝ) + 1 / 2) by ring, abs_mul, abs_two] at this
      linarith
    nlinarith
  have hwz : ‖(w - S.ef z) ν‖ ≤ sp S.L S.k j := by
    have h1 := (norm_le_pi_norm (w - S.ef z) ν).trans (mem_cell.1 hw)
    linarith
  have e : (w - cornerPt S m k) ν = (w - S.ef z) ν + (S.ef z - cornerPt S m k) ν := by simp
  rw [e]
  have hm₀' : ‖(S.ef z - cornerPt S m k) ν‖ = |v| := by rw [Pi.sub_apply, hm₀n, hvn]
  push_cast
  linarith [norm_add_le ((w - S.ef z) ν) ((S.ef z - cornerPt S m k) ν)]

end RetainedSmallField
end CoreLean
