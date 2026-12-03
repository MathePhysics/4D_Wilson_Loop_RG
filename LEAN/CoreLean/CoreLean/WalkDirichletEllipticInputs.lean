import CoreLean.WalkVecConstrQ
import CoreLean.WalkVecCurvSite
import CoreLean.WalkAsLocal
import CoreLean.SFHessComp

/-! Regional inputs for the elliptic commutator in a wide Dirichlet domain. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SFBox SFBox.SeqDomBox SmallPlaquettes
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

set_option maxHeartbeats 2200000 in
-- The positive layer is inside the wide domain, so truncation gives a regular whole-lattice field.
/-- The averaging derivative has its box bound at a configuration
specified by gauge agreement near a wide Dirichlet domain. -/
theorem Qat_dirichlet_bound_of_agree (h₀ : ℕ) (hh₀ : 1 ≤ h₀)
    (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ c Ko C : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ T : SeqDom, SequenceAverages.hS T = h₀ →
        ∀ (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
          (hn : ∀ l, 4 * SequenceAverages.hS T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS T) T.mT T.k l)
          {D : Set (Site (SequenceAverages.N0 T))}, WideDom T D →
          ∀ {X : Form1 N (SequenceAverages.N0 T)} {α : ℝ}, RegFieldOn T D X α →
          0 ≤ α → α * T.L ≤ c → Ko * (α * T.L) ≤ c →
          Real.exp (4 * (T.L : ℝ) ^ 3 * C * (Ko * (α * T.L))) - 1 ≤ 1 →
          ∀ (u : Site (SequenceAverages.N0 T) → GLN),
            (∀ z, (u z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
          ∀ U : Config N (SequenceAverages.N0 T),
            (∀ μ z, z ∈ nearD T D → U μ z = (cfgX X).gauge u μ z) →
          ∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
            q ∈ QB T → ‖Qat T U F q‖ ≤ 3 * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
              ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖ := by
  obtain ⟨c, Ko, C, hc, hKo, hC, hQ⟩ := Qat_walk_bound h₀ hh₀ G hGc (NeZero.pos N)
  refine ⟨c, Ko, C, hc, hKo, hC, ?_⟩
  intro T hT hRM hn ΩD hwide X α hX hα hsmall hKoα hexp u hu U hU F q hq
  have hD (z : Site (SequenceAverages.N0 T)) (hz : T.ef z ∈ T.Ω 1) : z ∈ ΩD :=
    (hwide.hwide z hz).1
  have hX' := regField_truncD hD hX hα
  have hU' (μ : Fin 4) (z : Site (SequenceAverages.N0 T)) (hz : z ∈ ΩD) (_ : z + unit _ μ ∈ ΩD) :
      U μ z = (cfgX (truncD T ΩD X)).gauge u μ z := by
    have hz' := mem_nearD_of_mem (S := T) hz
    rw [hU μ z hz']
    change u z * expU (Complex.I • X μ z) * (u (z + unit _ μ))⁻¹ =
      u z * expU (Complex.I • truncD T ΩD X μ z) * (u (z + unit _ μ))⁻¹
    rw [truncD_of_mem hz']
  exact hQ T hT hRM hn hX' hα hsmall hKoα hexp u hu hD hwide U hU' F q hq

/-- Two coordinate steps of opposite signs move a site by at most one in
the maximum-coordinate distance. -/
private theorem dinf_add_sub_unit_le_one {n : ℕ} [NeZero n] (x : Site n) (μ ν : Fin 4) :
    Blocks.dinf (x + unit n μ - unit n ν) x ≤ 1 := by
  unfold Blocks.dinf
  refine Finset.sup_le fun j _ => ?_
  rw [Pi.sub_apply, Pi.add_apply,
    show x j + unit n μ j - unit n ν j - x j = unit n μ j - unit n ν j by abel]
  simp only [unit, Pi.single_apply]
  split_ifs
  · simp [Blocks.cd_zero]
  · simpa using Blocks.cd_intCast_le (N := n) (1 : ℤ)
  · simpa using Blocks.cd_intCast_le (N := n) (-1 : ℤ)
  · simp [Blocks.cd_zero]

private theorem plaquette_starts_near_site (T : SeqDom)
    {D : Set (Site (SequenceAverages.N0 T))} {x y : Site (SequenceAverages.N0 T)}
    {κ μ ν : Fin 4} (hx : x ∈ D) (h : Contains μ ν y κ x) :
    y ∈ nearD T D ∧ y + unit _ μ ∈ nearD T D ∧ y + unit _ ν ∈ nearD T D := by
  have hbase (z : Site (SequenceAverages.N0 T)) (hz : Blocks.dinf z x ≤ 1) :
      z ∈ nearD T D := ⟨x, hx, hz⟩
  rcases h with ⟨rfl, rfl | he⟩ | ⟨rfl, he | rfl⟩
  · exact ⟨mem_nearD_of_mem hx, hbase _ (dinf_add_unit _ _), hbase _ (dinf_add_unit _ _)⟩
  · refine ⟨hbase _ ?_, hbase _ ?_, ?_⟩
    · rw [← he, Blocks.dinf_comm]
      exact dinf_add_unit _ _
    · rw [show y + unit _ μ = x + unit _ μ - unit _ ν by rw [← he]; abel]
      exact dinf_add_sub_unit_le_one x μ ν
    · rw [he]
      exact mem_nearD_of_mem hx
  · refine ⟨hbase _ ?_, ?_, hbase _ ?_⟩
    · rw [← he, Blocks.dinf_comm]
      exact dinf_add_unit _ _
    · rw [he]
      exact mem_nearD_of_mem hx
    · rw [show y + unit _ ν = x + unit _ ν - unit _ μ by rw [← he]; abel]
      exact dinf_add_sub_unit_le_one x ν μ
  · exact ⟨mem_nearD_of_mem hx, hbase _ (dinf_add_unit _ _), hbase _ (dinf_add_unit _ _)⟩

set_option maxHeartbeats 3600000 in
-- Each corner of an adjacent plaquette is in the predecessor layer of the observation site.
/-- Curvature at a bond based in the retained domain obeys the scale bound needed by the
elliptic commutator, under the local Dirichlet gauge agreement. -/
theorem dirichlet_plaquette_curvature_pair_bound (T : SeqDom) (G : GaugeGroup N)
    (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    {D : Set (Site (SequenceAverages.N0 T))} (hwide : WideDom T D)
    {X : Form1 N (SequenceAverages.N0 T)} {α : ℝ} (hX : RegFieldOn T D X α)
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512)
    (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (hu : ∀ z, (u z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hU : ∀ μ z, z ∈ nearD T D → U μ z = (cfgX X).gauge u μ z)
    {κ μ ν : Fin 4} {x y : Site (SequenceAverages.N0 T)}
    (hx : x ∈ D) (hc : Contains μ ν y κ x) :
    ‖((plaq U μ ν y : GLN) : Mat) - 1‖ ≤
      (10 * α * T.L) * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹ ∧
    ‖((plaq U μ ν y : GLN) : Mat) - 1‖ ≤
      (10 * α * (T.L : ℝ) ^ 2) * (((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) ^ 2 := by
  let Y := truncD T D X
  let L := (T.L : ℝ)
  let j := T.toDomSeq.sc x
  let i := j - 1
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast T.Lpos
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hRM₀ : 1 ≤ T.R * T.L ^ T.mM := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.ne_of_gt (zero_lt_one.trans_le T.one_le_R)) (pow_ne_zero _ T.Lpos.ne'))
  have hReg : RegField T Y α := regField_truncD (fun z hz => (hwide.hwide z hz).1) hX hα
  have hU' (μ : Fin 4) (z : Site (SequenceAverages.N0 T)) (hz : z ∈ nearD T D) :
      U μ z = (cfgX Y).gauge u μ z := by
    rw [hU μ z hz]
    change u z * expU (Complex.I • X μ z) * (u (z + unit _ μ))⁻¹ =
      u z * expU (Complex.I • truncD T D X μ z) * (u (z + unit _ μ))⁻¹
    rw [truncD_of_mem hz]
  obtain ⟨hyD, hμD, hνD⟩ := plaquette_starts_near_site T hx hc
  have hy : Blocks.dinf y x ≤ 1 := by
    rcases hc with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
    · rw [dinf_self'' T]; omega
    · rw [Blocks.dinf_comm]; exact dinf_add_unit _ _
    · rw [Blocks.dinf_comm]; exact dinf_add_unit _ _
    · rw [dinf_self'' T]; omega
  have htop : Blocks.dinf (y + unit _ μ + unit _ ν) x ≤ 2 := by
    rcases hc with ⟨_, rfl | e⟩ | ⟨_, e | rfl⟩
    · exact (dinf_add_unit_le T (y + unit _ μ) y ν).trans (by have := dinf_add_unit y μ; omega)
    · rw [add_right_comm y (unit _ μ) (unit _ ν), e]
      exact (dinf_add_unit _ _).trans (by norm_num)
    · rw [e]
      exact (dinf_add_unit _ _).trans (by norm_num)
    · exact (dinf_add_unit_le T (y + unit _ μ) y ν).trans (by have := dinf_add_unit y μ; omega)
  have hLayer (z : Site (SequenceAverages.N0 T)) (hz : Blocks.dinf z x ≤ 2) :
      z ∈ T.toDomSeq.Ω i := by
    have hd : (Blocks.dinf z x : ℝ) ≤ 2 := by exact_mod_cast hz
    have hpa : (1 : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc z := one_le_pow₀ hL
    have hprod := mul_le_mul_of_nonneg_right hRM (by positivity : 0 ≤ (T.L : ℝ) ^ T.toDomSeq.sc z)
    have he := mul_le_mul_of_nonneg_left hpa (by positivity : 0 ≤ 2 * (T.L : ℝ))
    have hsc := sc_le_succ_of_near T hRM₀ (x := z) (z := x) (by
      linarith only [hd, hprod, he, hL])
    exact (T.toDomSeq.mem_iff z i).2 (by dsimp only [i, j]; omega)
  rw [plaq_U_eq U (cfgX Y) u hu μ ν y (hU' μ y hyD) (hU' ν _ hμD)
    (hU' μ _ hνD) (hU' ν y hyD)]
  have hplaq := plaq_cfgX T G (NeZero.pos N) hReg hα hα' μ ν y i
    (hLayer y (by omega))
    (hLayer _ ((dinf_add_unit_le T y x μ).trans (by omega)))
    (hLayer _ ((dinf_add_unit_le T y x ν).trans (by omega)))
    (hLayer _ htop)
  constructor
  · refine hplaq.trans ?_
    have hp : L ^ j ≤ L * (L ^ i) ^ 2 := by
      rw [← pow_mul, ← pow_succ']
      exact pow_le_pow_right₀ hL (by dsimp only [i]; omega)
    have hpow : (L ^ i)⁻¹ ^ 2 ≤ L * (L ^ j)⁻¹ := by
      have hi := pow_pos hL₀ i
      calc
        _ = 1 / (L ^ i) ^ 2 := by field_simp [hi.ne']
        _ ≤ L / L ^ j := (div_le_div_iff₀ (by positivity) (pow_pos hL₀ _)).mpr
          (by simpa only [one_mul] using hp)
        _ = _ := div_eq_mul_inv _ _
    change 10 * α * (L ^ i)⁻¹ ^ 2 ≤ (10 * α * L) * (L ^ j)⁻¹
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)
  · refine hplaq.trans ?_
    have hp : L ^ j ≤ L * L ^ i := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hL (by dsimp only [i]; omega)
    have hi : 0 < L ^ i := pow_pos hL₀ _
    have hinv : (L ^ i)⁻¹ ≤ L * (L ^ j)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv]
      exact (div_le_div_iff₀ hi (pow_pos hL₀ _)).mpr (by simpa only [one_mul] using hp)
    have hpower := pow_le_pow_left₀ (inv_nonneg.mpr hi.le) hinv 2
    change 10 * α * (L ^ i)⁻¹ ^ 2 ≤ (10 * α * L ^ 2) * ((L ^ j)⁻¹) ^ 2
    exact (mul_le_mul_of_nonneg_left hpower (by positivity)).trans_eq (by ring)

/-- The first-power scale bound for curvature at a retained base site. -/
theorem dirichlet_plaquette_curvature_bound_at_site (T : SeqDom) (G : GaugeGroup N)
    (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    {D : Set (Site (SequenceAverages.N0 T))} (hwide : WideDom T D)
    {X : Form1 N (SequenceAverages.N0 T)} {α : ℝ} (hX : RegFieldOn T D X α)
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512)
    (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (hu : ∀ z, (u z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hU : ∀ μ z, z ∈ nearD T D → U μ z = (cfgX X).gauge u μ z)
    {κ μ ν : Fin 4} {x y : Site (SequenceAverages.N0 T)}
    (hx : x ∈ D) (hc : Contains μ ν y κ x) :
    ‖((plaq U μ ν y : GLN) : Mat) - 1‖ ≤
      (10 * α * T.L) * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹ :=
  (dirichlet_plaquette_curvature_pair_bound T G hRM hwide hX hα hα' U u hu hU hx hc).1

/-- The curvature bound on a bond whose two endpoints are retained. -/
theorem dirichlet_plaquette_curvature_bound (T : SeqDom) (G : GaugeGroup N)
    (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    {D : Set (Site (SequenceAverages.N0 T))} (hwide : WideDom T D)
    {X : Form1 N (SequenceAverages.N0 T)} {α : ℝ} (hX : RegFieldOn T D X α)
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512)
    (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (hu : ∀ z, (u z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hU : ∀ μ z, z ∈ nearD T D → U μ z = (cfgX X).gauge u μ z)
    {κ μ ν : Fin 4} {x y : Site (SequenceAverages.N0 T)}
    (hx : x ∈ D) (_hx' : x + unit _ κ ∈ D) (hc : Contains μ ν y κ x) :
    ‖((plaq U μ ν y : GLN) : Mat) - 1‖ ≤
      (10 * α * T.L) * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹ :=
  dirichlet_plaquette_curvature_bound_at_site T G hRM hwide hX hα hα' U u hu hU hx hc

end WalkLocal
end CoreLean
