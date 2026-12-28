module

public import CoreLean.GridU2
public import CoreLean.GridU3

@[expose] public section

/-! # The bonds of the step under the grid map of the level `n`

The point of a site of `T^{(j)}` is the point of its fine site (`levelPoint_eq_ef`), so the bonds of `T^{(n)}` and of
`T^{(n+1)}` with an end at a fine site of `X` have an end in `𝒪` in both settings (`WGrid.hO`, `WGrid.hO'`). A site
of `T^{(n)}` is the first end `Ly` of a site of `T^{(n+1)}` exactly when its fine site lies on the lattice of the
scale `n + 1` (`range_up_iff`), which a grid map carries both ways; so the bond `(ν, w)` is the central bond of a
bond of `𝖼(𝒪)` exactly when `(ν, τₙw)` is (`central_iff`, `WGrid.central_corr`), and `𝖻^*(𝒪)` corresponds near `X`
(`WGrid.bStarO_corr`).
* `levelPoint_eq_ef`, `range_up_iff`, `central_iff`, `WGrid.range_up_corr`, `WGrid.central_corr`,
  `WGrid.bStarO_corr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths MultiscaleAverages SequenceAverages Blocks RetainedUnit

variable {N : ℕ}

/-- **The point of a site of `T^{(j)}` is the point of its fine site.** -/
lemma levelPoint_eq_ef (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (z : Site (nn (hS S) S.mT S.k j)) :
    RetainedGauge.levelPoint S j z = S.ef (upN (hS S) S.mT S.k j z) := by
  rw [← RetainedGauge.levelPoint_ups S hj z, RetainedUnit.ups_eq_upTo, ← upN_eq_upTo]
  rfl

/-- **The first ends of the bonds of `T^{(n+1)}` are the sites of `T^{(n)}` with their fine site on the lattice of
the scale `n + 1`.** -/
lemma range_up_iff (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (u : Site (nn (hS S) S.mT S.k n)) :
    (∃ y, up (hS S) S.mT S.k n y = u) ↔ InLat S.L (n + 1) (upN (hS S) S.mT S.k n u) := by
  constructor
  · rintro ⟨y, rfl⟩
    have h := RetainedUnit.inLat_ups S hn y
    rw [RetainedUnit.ups_eq_upTo, ← upN_eq_upTo] at h
    exact h
  · intro h
    refine ⟨crd S (n + 1) (S.ef (upN (hS S) S.mT S.k n u)), ?_⟩
    have e := upN_crd S (n + 1) hn _ h
    apply RetainedUnit.ups_injective' _ _ _ n (by omega)
    rw [RetainedUnit.ups_eq_upTo, RetainedUnit.ups_eq_upTo, ← upN_eq_upTo, ← upN_eq_upTo]
    exact e

/-- **A bond of `T^{(n)}` is the central bond of a bond of `𝖼(𝒪)` exactly when `z − he_ν` is a first end**, when
the point of `z − he_ν` lies in `𝒪`. -/
lemma central_iff (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (ν : Fin 4) (w : Site (nn (hS S) S.mT S.k n))
    (hO : RetainedGauge.levelPoint S n (ofs w (-(Pi.single ν ((hS S : ℕ) : ℤ)))) ∈ stepO S n) :
    (∃ c ∈ cO S n, cb (hS S) S.mT S.k n c = (ν, w)) ↔
      ∃ y, up (hS S) S.mT S.k n y = ofs w (-(Pi.single ν ((hS S : ℕ) : ℤ))) := by
  constructor
  · rintro ⟨c, -, hc⟩
    obtain ⟨-, e⟩ := cm_of_cb S n hc
    exact ⟨c.2, e⟩
  · rintro ⟨y, hy⟩
    refine ⟨(ν, y), Or.inl ?_, ?_⟩
    · show RetainedGauge.levelPoint S (n + 1) y ∈ stepO S n
      rw [← RetainedGauge.levelPoint_up S (by omega) y, hy]
      exact hO
    · show (ν, ofs (up (hS S) S.mT S.k n y) (Pi.single ν ((hS S : ℕ) : ℤ))) = (ν, w)
      rw [hy, ofs_ofs, neg_add_cancel, ofs_zero]

/-- The second end of the bond of `T^{(n+1)}` whose first end is `z − he_ν` is `z + (h + 1)e_ν`. -/
lemma ofs_central_end {m : ℕ} (w : Site m) (ν : Fin 4) (h : ℕ) :
    ofs (ofs w (-(Pi.single ν ((h : ℕ) : ℤ)))) (Pi.single ν ((2 * h + 1 : ℕ) : ℤ)) =
      ofs w (Pi.single ν (((h : ℕ) : ℤ) + 1)) := by
  rw [ofs_ofs]
  congr 1
  funext i
  by_cases hi : i = ν
  · subst hi
    simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_same]
    push_cast
    ring
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_of_ne hi, neg_zero, add_zero]

/-- **A bond of `T^{(n)}` is the central bond of a bond of `𝖼(𝒪)` exactly when `z − he_ν` is a first end and one of
the ends `z − he_ν`, `z + (h + 1)e_ν` of that bond lies in `𝒪`.** -/
lemma central_iff_ends (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (ν : Fin 4) (w : Site (nn (hS S) S.mT S.k n)) :
    (∃ c ∈ cO S n, cb (hS S) S.mT S.k n c = (ν, w)) ↔
      (∃ y, up (hS S) S.mT S.k n y = ofs w (-(Pi.single ν ((hS S : ℕ) : ℤ)))) ∧
        (RetainedGauge.levelPoint S n (ofs w (-(Pi.single ν ((hS S : ℕ) : ℤ)))) ∈ stepO S n ∨
          RetainedGauge.levelPoint S n (ofs w (Pi.single ν (((hS S : ℕ) : ℤ) + 1))) ∈ stepO S n) := by
  -- the points of the two ends of the bond `(ν, y)`
  have e1 : ∀ y, RetainedGauge.levelPoint S (n + 1) y =
      RetainedGauge.levelPoint S n (up (hS S) S.mT S.k n y) := fun y =>
    (RetainedGauge.levelPoint_up S (by omega) y).symm
  have e2 : ∀ y, up (hS S) S.mT S.k n y = ofs w (-(Pi.single ν ((hS S : ℕ) : ℤ))) →
      RetainedGauge.levelPoint S (n + 1) (y + unit _ ν) =
        RetainedGauge.levelPoint S n (ofs w (Pi.single ν (((hS S : ℕ) : ℤ) + 1))) := fun y hy => by
    rw [e1, up_add_unit S (by omega) y ν, hy, ← ofs_central_end w ν (hS S)]
    rfl
  constructor
  · rintro ⟨⟨μ, y⟩, hcO, hc⟩
    obtain ⟨h1, e⟩ := cm_of_cb S n hc
    have h1 : μ = ν := h1
    subst h1
    have hy : up (hS S) S.mT S.k n y = ofs w (-(Pi.single μ ((hS S : ℕ) : ℤ))) := e
    refine ⟨⟨y, hy⟩, ?_⟩
    rcases hcO with h | h
    · left
      have h' : RetainedGauge.levelPoint S (n + 1) y ∈ stepO S n := h
      rwa [e1, hy] at h'
    · right
      have h' : RetainedGauge.levelPoint S (n + 1) (y + unit _ μ) ∈ stepO S n := h
      rwa [e2 y hy] at h'
  · rintro ⟨⟨y, hy⟩, hO⟩
    refine ⟨(ν, y), ?_, ?_⟩
    · rcases hO with h | h
      · left
        show RetainedGauge.levelPoint S (n + 1) y ∈ stepO S n
        rw [e1, hy]
        exact h
      · right
        show RetainedGauge.levelPoint S (n + 1) (y + unit _ ν) ∈ stepO S n
        rw [e2 y hy]
        exact h
    · show (ν, ofs (up (hS S) S.mT S.k n y) (Pi.single ν ((hS S : ℕ) : ℤ))) = (ν, w)
      rw [hy, ofs_ofs, neg_add_cancel, ofs_zero]

namespace WGrid

variable (G : WGrid)

/-- **The points of `T^{(n)}` with their fine sites in `X` lie in `𝒪` exactly when their images lie in `𝒪'`.** -/
lemma stepO_corr {u : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (hu : upN (hS G.T) G.T.mT G.T.k G.n u ∈ G.X) :
    RetainedGauge.levelPoint G.S' G.n (G.τn u) ∈ stepO G.S' G.n ↔
      RetainedGauge.levelPoint G.S G.n u ∈ stepO G.S G.n := by
  have e : (RetainedGauge.levelPoint G.S' G.n (G.τn u) ∈ stepO G.S' G.n) =
      (G.S'.ef (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n u)) ∈ stepO G.S' G.n) :=
    congrArg (fun p => p ∈ stepO G.S' G.n) ((levelPoint_eq_ef G.S' G.n_le_kT' _).trans
      (congrArg G.S'.ef (G.upN_τn hu)))
  have e' : (RetainedGauge.levelPoint G.S G.n u ∈ stepO G.S G.n) =
      (G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n u) ∈ stepO G.S G.n) :=
    congrArg (fun p => p ∈ stepO G.S G.n) (levelPoint_eq_ef G.S G.n_le_kT u)
  rw [e, e']
  exact G.hOcorr _ hu

/-- The lattice of the scale `n + 1` divides the sides of both tori and `L^{m_M + n + 1}`. -/
lemma dvd_sides1 : G.T.L ^ (G.n + 1) ∣ G.T.L ^ (G.T.mM + G.n + 1) ∧
    G.T.L ^ (G.n + 1) ∣ SequenceAverages.N0 G.T ∧ G.T.L ^ (G.n + 1) ∣ SequenceAverages.N0 G.T' := by
  refine ⟨pow_dvd_pow _ (by omega), ?_, ?_⟩
  · rw [SequenceAverages.N0_eq]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := G.hjk; show G.n + 1 ≤ G.S.mT + G.S.k; omega)) _
  · rw [SequenceAverages.N0_eq]
    have hL : G.T'.L = G.T.L := by show G.S'.L = G.S.L; exact G.hL
    rw [hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := G.hjk; show G.n + 1 ≤ G.S'.mT + G.S'.k; rw [G.hk]; omega)) _

/-- **`τₙ` carries the first ends of the bonds of `T^{(n+1)}` both ways.** -/
lemma range_up_corr {u : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (hu : upN (hS G.T) G.T.mT G.T.k G.n u ∈ G.X) :
    (∃ y, up (hS G.T) G.T.mT G.T.k G.n y = u) ↔ (∃ y', up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn u) := by
  obtain ⟨h1, h2, h3⟩ := G.dvd_sides1
  have hL : G.T'.L = G.T.L := by show G.S'.L = G.S.L; exact G.hL
  have hk1 : G.n + 1 ≤ G.T.k := G.hjk
  have hk1' : G.n + 1 ≤ G.T'.k := by have := G.hjk; show G.n + 1 ≤ G.S'.k; rw [G.hk]; exact this
  rw [range_up_iff G.T hk1, range_up_iff G.T' hk1', G.upN_τn hu]
  exact ⟨fun h => G.τ.inLat_map rfl h1 h2 h3 hL hu h, fun h => G.τ.inLat_of_map rfl h1 h2 h3 hL hu h⟩

/-- Offsets of size at most `h` at the level `n` are small compared with the sides of the tori. -/
lemma small_off (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤ ((hS G.T : ℕ) : ℤ)) :
    (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
    (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)) := by
  have hLh : G.T.L = 2 * hS G.T + 1 := SequenceAverages.L_eq G.T
  have hk1 : G.n + 1 ≤ G.T.k := G.hjk
  have hk1' : G.n + 1 ≤ G.T'.k := by have := G.hjk; show G.n + 1 ≤ G.S'.k; rw [G.hk]; exact this
  have hL : G.T'.L = G.T.L := by show G.S'.L = G.S.L; exact G.hL
  have hb : ∀ i, |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| ≤ (((2 * hS G.T + 1) ^ G.n * hS G.T : ℕ) : ℤ) :=
    fun i => by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      push_cast
      exact mul_le_mul_of_nonneg_left (hv i) (by positivity)
  have hpow : (2 * hS G.T + 1) ^ G.n * hS G.T < G.T.L ^ (G.T.mT + G.T.k) := by
    rw [hLh]
    calc (2 * hS G.T + 1) ^ G.n * hS G.T < (2 * hS G.T + 1) ^ G.n * (2 * hS G.T + 1) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = (2 * hS G.T + 1) ^ (G.n + 1) := (pow_succ _ _).symm
      _ ≤ (2 * hS G.T + 1) ^ (G.T.mT + G.T.k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow' : (2 * hS G.T + 1) ^ G.n * hS G.T < G.T'.L ^ (G.T'.mT + G.T'.k) := by
    rw [hL, hLh]
    calc (2 * hS G.T + 1) ^ G.n * hS G.T < (2 * hS G.T + 1) ^ G.n * (2 * hS G.T + 1) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = (2 * hS G.T + 1) ^ (G.n + 1) := (pow_succ _ _).symm
      _ ≤ (2 * hS G.T + 1) ^ (G.T'.mT + G.T'.k) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := hb i
    rw [SequenceAverages.N0_eq]
    have h2 : (((2 * hS G.T + 1) ^ G.n * hS G.T : ℕ) : ℤ) < ((G.T.L ^ (G.T.mT + G.T.k) : ℕ) : ℤ) := by
      exact_mod_cast hpow
    push_cast at h1 h2 ⊢
    omega
  · have h1 := hb i
    rw [SequenceAverages.N0_eq]
    have h2 : (((2 * hS G.T + 1) ^ G.n * hS G.T : ℕ) : ℤ) < ((G.T'.L ^ (G.T'.mT + G.T'.k) : ℕ) : ℤ) := by
      exact_mod_cast hpow'
    push_cast at h1 h2 ⊢
    omega

/-- Offsets of size at most `h + 1` at the level `n` are small compared with the sides of the tori. -/
lemma small_off1 (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤ ((hS G.T : ℕ) : ℤ) + 1) :
    (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
    (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)) := by
  have hLh : G.T.L = 2 * hS G.T + 1 := SequenceAverages.L_eq G.T
  have hk1 : G.n + 1 ≤ G.T.k := G.hjk
  have hk1' : G.n + 1 ≤ G.T'.k := by have := G.hjk; show G.n + 1 ≤ G.S'.k; rw [G.hk]; exact this
  have hL : G.T'.L = G.T.L := by show G.S'.L = G.S.L; exact G.hL
  have hh1 := G.hS_pos
  have hb : ∀ i, |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| ≤ (((2 * hS G.T + 1) ^ G.n * (hS G.T + 1) : ℕ) : ℤ) :=
    fun i => by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      push_cast
      exact mul_le_mul_of_nonneg_left (hv i) (by positivity)
  have hpow : (2 * hS G.T + 1) ^ G.n * (hS G.T + 1) < G.T.L ^ (G.T.mT + G.T.k) := by
    rw [hLh]
    calc (2 * hS G.T + 1) ^ G.n * (hS G.T + 1) < (2 * hS G.T + 1) ^ G.n * (2 * hS G.T + 1) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = (2 * hS G.T + 1) ^ (G.n + 1) := (pow_succ _ _).symm
      _ ≤ (2 * hS G.T + 1) ^ (G.T.mT + G.T.k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow' : (2 * hS G.T + 1) ^ G.n * (hS G.T + 1) < G.T'.L ^ (G.T'.mT + G.T'.k) := by
    rw [hL, hLh]
    calc (2 * hS G.T + 1) ^ G.n * (hS G.T + 1) < (2 * hS G.T + 1) ^ G.n * (2 * hS G.T + 1) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = (2 * hS G.T + 1) ^ (G.n + 1) := (pow_succ _ _).symm
      _ ≤ (2 * hS G.T + 1) ^ (G.T'.mT + G.T'.k) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := hb i
    rw [SequenceAverages.N0_eq]
    have h2 : (((2 * hS G.T + 1) ^ G.n * (hS G.T + 1) : ℕ) : ℤ) < ((G.T.L ^ (G.T.mT + G.T.k) : ℕ) : ℤ) := by
      exact_mod_cast hpow
    push_cast at h1 h2 ⊢
    omega
  · have h1 := hb i
    rw [SequenceAverages.N0_eq]
    have h2 : (((2 * hS G.T + 1) ^ G.n * (hS G.T + 1) : ℕ) : ℤ) < ((G.T'.L ^ (G.T'.mT + G.T'.k) : ℕ) : ℤ) := by
      exact_mod_cast hpow'
    push_cast at h1 h2 ⊢
    omega

/-- The second end `(h + 1)e_ν` has the size `h + 1`. -/
lemma abs_end_off (ν : Fin 4) (h : ℕ) : ∀ i, |(Pi.single ν (((h : ℕ) : ℤ) + 1) : Fin 4 → ℤ) i| ≤ ((h : ℕ) : ℤ) + 1 :=
  fun i => by
    by_cases hi : i = ν
    · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (by positivity)]
    · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity

/-- The central offset `−he_ν` has the size `h`. -/
lemma abs_central_off (ν : Fin 4) (h : ℕ) : ∀ i, |(-(Pi.single ν ((h : ℕ) : ℤ)) : Fin 4 → ℤ) i| ≤ ((h : ℕ) : ℤ) :=
  fun i => by
    rw [Pi.neg_apply, abs_neg]
    by_cases hi : i = ν
    · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]
    · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity

/-- **The central bonds of `𝖼(𝒪)` correspond under `τₙ`**, for a bond whose candidate first and second ends of the
bond of `T^{(n+1)}` have their fine sites in `X`. -/
lemma central_corr (ν : Fin 4) {w : Site (nn (hS G.T) G.T.mT G.T.k G.n)}
    (hw : upN (hS G.T) G.T.mT G.T.k G.n w ∈ G.X)
    (hu : upN (hS G.T) G.T.mT G.T.k G.n (ofs w (-(Pi.single ν ((hS G.T : ℕ) : ℤ)))) ∈ G.X)
    (hv : upN (hS G.T) G.T.mT G.T.k G.n (ofs w (Pi.single ν (((hS G.T : ℕ) : ℤ) + 1))) ∈ G.X) :
    (∃ c ∈ cO G.S G.n, RetainedUnit.cb (hS G.S) G.S.mT G.S.k G.n c = (ν, w)) ↔
      (∃ c' ∈ cO G.S' G.n, RetainedUnit.cb (hS G.S') G.S'.mT G.S'.k G.n c' = (G.τ.σ ν, G.τn w)) := by
  have hk1 : G.n + 1 ≤ G.S.k := G.hjk
  have hk1' : G.n + 1 ≤ G.S'.k := by have := G.hjk; rw [G.hk]; exact this
  set w₀ : Fin 4 → ℤ := -(Pi.single ν ((hS G.T : ℕ) : ℤ)) with hw₀
  set w₁ : Fin 4 → ℤ := Pi.single ν (((hS G.T : ℕ) : ℤ) + 1) with hw₁
  obtain ⟨hs, hs'⟩ := G.small_off w₀ (abs_central_off ν (hS G.T))
  obtain ⟨hs1, hs1'⟩ := G.small_off1 w₁ (abs_end_off ν (hS G.T))
  have hτ := G.τn_ofs w₀ hw hu hs hs'
  have hτ1 := G.τn_ofs w₁ hw hv hs1 hs1'
  have eS : (-(Pi.single ν ((hS G.S : ℕ) : ℤ)) : Fin 4 → ℤ) = w₀ := rfl
  have eS' : (-(Pi.single (G.τ.σ ν) ((hS G.S' : ℕ) : ℤ)) : Fin 4 → ℤ) = w₀ ∘ G.τ.σ.symm := by
    rw [hw₀, show hS G.S' = hS G.T from G.hS_eq, neg_single_comp_symm]
  have eS1 : (Pi.single ν (((hS G.S : ℕ) : ℤ) + 1) : Fin 4 → ℤ) = w₁ := rfl
  have eS1' : (Pi.single (G.τ.σ ν) (((hS G.S' : ℕ) : ℤ) + 1) : Fin 4 → ℤ) = w₁ ∘ G.τ.σ.symm := by
    rw [hw₁, show hS G.S' = hS G.T from G.hS_eq, single_comp_symm]
  refine (central_iff_ends G.S hk1 ν w).trans (Iff.trans ?_ (central_iff_ends G.S' hk1' (G.τ.σ ν) (G.τn w)).symm)
  rw [eS, eS', eS1, eS1']
  have hm := G.range_up_corr hu
  rw [hτ] at hm
  have hA := G.stepO_corr hu
  have hB := G.stepO_corr hv
  rw [hτ] at hA
  rw [hτ1] at hB
  exact and_congr hm (or_congr hA.symm hB.symm)

/-- **`𝖻^*(𝒪)` corresponds under `τₙ` near `X`**: for a bond whose ends and the ends of the candidate bond of
`T^{(n+1)}` have their fine sites in `X`. -/
lemma bStarO_corr (ν : Fin 4) {w : Site (nn (hS G.T) G.T.mT G.T.k G.n)}
    (hw : upN (hS G.T) G.T.mT G.T.k G.n w ∈ G.X)
    (hwe : upN (hS G.T) G.T.mT G.T.k G.n (ofs w (Pi.single ν 1)) ∈ G.X)
    (hu : upN (hS G.T) G.T.mT G.T.k G.n (ofs w (-(Pi.single ν ((hS G.T : ℕ) : ℤ)))) ∈ G.X)
    (hv : upN (hS G.T) G.T.mT G.T.k G.n (ofs w (Pi.single ν (((hS G.T : ℕ) : ℤ) + 1))) ∈ G.X) :
    ((G.τ.σ ν, G.τn w) ∈ bStarO G.S' G.n ↔ (ν, w) ∈ bStarO G.S G.n) := by
  have hh1 := G.hS_pos
  have he1 : ∀ i, |(Pi.single ν (1 : ℤ) : Fin 4 → ℤ) i| ≤ ((hS G.T : ℕ) : ℤ) := fun i =>
    (abs_single_le_one ν i (c := 1) (by simp)).trans (by exact_mod_cast hh1)
  obtain ⟨hs, hs'⟩ := G.small_off _ he1
  have hτe := G.τn_ofs _ hw hwe hs hs'
  -- the bonds of `𝖻(𝒪)`
  have hb : (G.τ.σ ν, G.τn w) ∈ bO G.S' G.n ↔ (ν, w) ∈ bO G.S G.n := by
    have e' : ((G.τn w : Site (nn (hS G.S') G.S'.mT G.S'.k G.n)) + unit _ (G.τ.σ ν)) = G.τn (ofs w (Pi.single ν 1)) :=
      (add_unit_eq_ofs _ (G.τ.σ ν)).trans ((congrArg (ofs (G.τn w)) (single_comp_symm G.τ.σ ν 1)).symm.trans hτe.symm)
    have e : ((w : Site (nn (hS G.S) G.S.mT G.S.k G.n)) + unit _ ν) = ofs w (Pi.single ν 1) := add_unit_eq_ofs _ ν
    have h2 := G.stepO_corr hwe
    exact or_congr (G.stepO_corr hw)
      ((congrArg (fun p => RetainedGauge.levelPoint G.S' G.n p ∈ stepO G.S' G.n) e').to_iff.trans
        (h2.trans (congrArg (fun p => RetainedGauge.levelPoint G.S G.n p ∈ stepO G.S G.n) e).to_iff.symm))
  have hc := G.central_corr ν hw hu hv
  refine and_congr hb (not_congr ?_)
  exact ⟨fun ⟨c', hcO', hcb'⟩ => hc.2 ⟨c', hcO', hcb'⟩, fun ⟨c, hcO, hcb⟩ => hc.1 ⟨c, hcO, hcb⟩⟩

end WGrid

end GridMaps
end CoreLean
