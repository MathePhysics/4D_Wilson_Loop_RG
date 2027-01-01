module

public import CoreLean.WilsonLoop.Core.FirstAverageRows
public import CoreLean.WilsonLoop.Core.FirstRemainderLocal
public import CoreLean.WilsonLoop.Core.TranslatedPlaquetteTests
public import CoreLean.WilsonLoop.Core.TwoLatticeCurrentSteps

/-!
# The local bounds of the linear part of the first average

At the trivial gauge field the average `Q₁𝐀` of a form `𝐀` on `T^{(-1)}` and its first differences
are means of the values and of the first differences of `𝐀` at fixed translates of the site
(`exists_firstQ_one_rows`, `exists_firstQ_one_differences`).  A mean is at most the bound of its
terms, so the two suprema of `Q₁𝐀` near a site, and the Hölder quotient of `∇Q₁𝐀` near a set of
sites, are at most those of `𝐀` on a neighbourhood, with the constants unchanged.  This is
Supplement `S-lem:two-lattice-current`(ii) for `Q₁𝐀`.

## Main statements

* `Finset.norm_sum_smul_le_of_sum_eq_one`: a mean is at most the bound of its terms of nonzero
  weight.
* `HolderBoundOn.sum_smul_of_sum_eq_one`: a mean of families of components has their Hölder bound.
* `IsFieldOfSize.firstQ_one_le`: the two suprema of `Q₁𝐀` at one site, from the size of `𝐀` on a
  set which contains the ball of radius `3L` about the lift of the site.
* `HolderBoundOn.gradU_firstQ_one`: the Hölder quotient of `∇Q₁𝐀` near a set of sites.

## Implementation notes

* The translates of the values are at most `3h`, and those of the first differences at most `5h`,
  where `L = 2h + 1`; with the other end of a bond and the corners of a plaquette they stay within
  `3L`.
* The two neighbourhoods of a set `S` in `HolderBoundOn.gradU_firstQ_one` are `liftNbhd S (6L)` and
  `runANbhd S 3` of `CoreLean.WilsonLoop.Core.TwoLatticeCurrent`, written out, so that this file
  lies below that one.
* The means of the components of `∇Q₁𝐀` have one row of weights for each pair of directions, so the
  weights in `HolderBoundOn.sum_smul_of_sum_eq_one` depend on the component.

## References

* Supplement `S-lem:two-lattice-current`(ii), `S-lem:curl-average`, `S-lem:difference-trivial-base`.
* Core `eq:holder`, `def:local-divergence-form`.
-/

public section

open Finset

open scoped Matrix.Norms.L2Operator

/-- **A mean is at most the bound of its terms**: if the weights `w_i ≥ 0` have the sum one and
`‖f_i‖ ≤ K` whenever `w_i ≠ 0`, then `‖Σ w_i f_i‖ ≤ K`. -/
theorem Finset.norm_sum_smul_le_of_sum_eq_one {ι E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Finset ι} {w : ι → ℝ} {f : ι → E} {K : ℝ} (hw₀ : ∀ i ∈ s, 0 ≤ w i)
    (hw : ∑ i ∈ s, w i = 1) (hf : ∀ i ∈ s, w i ≠ 0 → ‖f i‖ ≤ K) :
    ‖∑ i ∈ s, w i • f i‖ ≤ K := by
  have h := norm_sum_smul_sub_le_of_sum_eq_one (𝕜 := ℝ) (v := 0) hw
    fun i hi hi₀ ↦ (sub_zero (f i)).symm ▸ hf i hi hi₀
  rwa [sum_congr rfl fun i hi ↦ abs_of_nonneg (hw₀ i hi), hw, one_mul, sub_zero] at h

namespace CoreLean.WilsonLoop

open Blocks LatticePaths MultiscaleAverages Transports

variable {N : ℕ}

/-- **A mean of families of components has their Hölder bound** (Core `eq:holder`; Supplement
`S-lem:two-lattice-current`(ii)): the transport `Ad_{U(γ)}` is linear, so the difference of the
means at a pair of sites is the mean of the differences.  The weights may depend on the component;
only the families with a nonzero weight need the bound. -/
theorem HolderBoundOn.sum_smul_of_sum_eq_one {n : ℕ} {U : Config N n} {X T : Finset (Site n)}
    {s : ℕ} {ι κ : Type*} {cell : ι → Set (Fin 4 → ℤ)} {t : Finset κ} {w : ι → κ → ℝ}
    {g : κ → ι → Form0 N n} {c β : ℝ} (hw₀ : ∀ i, ∀ v ∈ t, 0 ≤ w i v)
    (hw : ∀ i, ∑ v ∈ t, w i v = 1)
    (hg : ∀ i, ∀ v ∈ t, w i v ≠ 0 → HolderBoundOn U X T s cell (g v) c β) :
    HolderBoundOn U X T s cell (fun i x ↦ ∑ v ∈ t, w i v • g v i x) c β := by
  intro i x x' γ hx hx' hγ h0 hs hX
  have e : Ad (U.hol γ) (∑ v ∈ t, w i v • g v i x') - ∑ v ∈ t, w i v • g v i x =
      ∑ v ∈ t, w i v • (Ad (U.hol γ) (g v i x') - g v i x) := by
    simp only [Ad_sum, ← Complex.coe_smul, Ad_smul, smul_sub, sum_sub_distrib]
  rw [e]
  exact norm_sum_smul_le_of_sum_eq_one (hw₀ i) (hw i)
    fun v hv hv₀ ↦ hg i v hv hv₀ i x x' γ hx hx' hγ h0 hs hX

section FirstAverage

variable {h m k : ℕ} [NeZero h] [NeZero m] {j : ℕ}

/-- **The two suprema of `Q₁𝐀` at one site** (Supplement `S-lem:two-lattice-current`(ii)): if `𝐀`
is of the size `ϱ` at the scale `j + 1` of the fine grid on a set `X` containing the ball of radius
`3L` about `Ly`, then `a_j ‖(Q₁𝐀)_ν‖ ≤ ϱ` and `a_j² ‖(∇_κ Q₁𝐀)_ν‖ ≤ ϱ` at `y`, the differences at
the spacing `a₀`.  Nothing is assumed of `𝐀` off `X`. -/
theorem IsFieldOfSize.firstQ_one_le {ϱ : ℝ} {X : Finset (Site (nn h m (k + 1) 0))}
    {A : Form1 N (nn h m (k + 1) 0)}
    (hA : IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1 X (j + 1) ϱ A)
    {y : Site (nn h m (k + 1) 1)} (hy : siteBox (up h m (k + 1) 0 y) (3 * (2 * h + 1)) ⊆ X)
    (κ ν : Fin 4) :
    (ChangeOfBase.grid h m k).spacing j * ‖firstQ 1 A ν (y.cast (nn_succ_succ h m k 0))‖ ≤ ϱ ∧
      (ChangeOfBase.grid h m k).spacing j ^ 2 *
        ‖Dfw ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 κ (firstQ 1 A ν)
          (y.cast (nn_succ_succ h m k 0))‖ ≤ ϱ := by
  have ht := (ChangeOfBase.isShift_grid h m k).spacing_succ j
  have ha := (ChangeOfBase.grid h m k).spacing_pos j
  -- A site near a translate of `Ly` lies in `X`.
  have hmem {v z : Site (nn h m (k + 1) 0)} {r : ℕ} (hv : dinf v 0 ≤ r)
      (hz : dinf z (up h m (k + 1) 0 y + v) + r ≤ 3 * (2 * h + 1)) : z ∈ X := by
    have hv' : dinf (up h m (k + 1) 0 y + v) (up h m (k + 1) 0 y) ≤ r := by
      simpa using (dinf_add_left v 0 (up h m (k + 1) 0 y)).trans_le hv
    exact hy (mem_siteBox.2 ((dinf_triangle z (up h m (k + 1) 0 y + v) _).trans (by omega)))
  constructor
  · obtain ⟨w, hw₀, hw, hr, hQ⟩ := exists_firstQ_one_rows (N := N) (h := h) (m := m) (k := k) ν
    rw [hQ, ← le_div_iff₀' ha]
    refine norm_sum_smul_le_of_sum_eq_one (fun v _ ↦ hw₀ v) hw fun v _ hv ↦ ?_
    rw [le_div_iff₀' ha, ← ht]
    refine hA.A_le (ν, up h m (k + 1) 0 y + v)
      (mem_bondsIn.2 ⟨hmem (hr v hv) ?_, hmem (hr v hv) ?_⟩)
    · rw [dinf_self]
      omega
    · exact (Nat.add_le_add_right (dinf_add_unit (up h m (k + 1) 0 y + v) ν) _).trans (by omega)
  · obtain ⟨w, hw₀, hw, hr, hQ⟩ :=
      exists_firstQ_one_differences (N := N) (h := h) (m := m) (k := k) κ ν
    rw [ChangeOfBase.spacing_zero_grid, Complex.ofReal_mul, Complex.ofReal_natCast, hQ,
      ← le_div_iff₀' (by positivity)]
    refine norm_sum_smul_le_of_sum_eq_one (fun v _ ↦ hw₀ v) hw fun v _ hv ↦ ?_
    rw [le_div_iff₀' (by positivity), ← ht]
    refine hA.grad_le _ κ ν (plaqCorners_subset_of_plaqCell fun o ho ↦ hmem (hr v hv) ?_)
    have ho₂ : dinf (ofs (up h m (k + 1) 0 y + v) o) (up h m (k + 1) 0 y + v) ≤ 2 :=
      dinf_le_of_mem_boxR_of_bounds ⟨o, fun _ ↦ ⟨le_rfl, le_rfl⟩, rfl⟩ fun σ ↦ by
        have := mem_Icc_of_mem_plaqCell ho σ
        exact ⟨by linarith [this.1], this.2⟩
    have hh := NeZero.pos h
    exact (Nat.add_le_add_right ho₂ _).trans (by omega)

/-- **The Hölder quotient of `∇Q₁𝐀`** (Supplement `S-lem:two-lattice-current`(ii)): if `∇𝐀` has the
Hölder bound `c` at the scale `j + 1` of the fine grid, formed on the sites of `T^{(-1)}` within the
distance `6a₀` of `S`, then `∇Q₁𝐀` has the bound `c` at the scale `j`, formed on the sites of
`T^{(0)}` within the distance `3a₀` of `S`.  Both are formed over the pairs whose box of cells lies
in the set (`HolderBoundOn`). -/
theorem HolderBoundOn.gradU_firstQ_one {c β : ℝ} {S : Finset (Site (nn h m (k + 1) 1))}
    {A : Form1 N (nn h m (k + 1) 0)}
    (hA : HolderBoundOn 1 (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1)))
      (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1))) ((2 * h + 1) ^ (j + 1))
      (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A) c β) :
    HolderBoundOn 1 (siteNbhd (S.map (Site.castEquiv (nn_succ_succ h m k 0)).toEmbedding) 3)
      (siteNbhd (S.map (Site.castEquiv (nn_succ_succ h m k 0)).toEmbedding) 3) ((2 * h + 1) ^ j)
      (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (gradU ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 (firstQ 1 A)) c β := by
  choose w hw₀ hw hr hQ using fun q : Fin 4 × Fin 4 ↦
    exists_firstQ_one_differences (N := N) (h := h) (m := m) (k := k) q.1 q.2
  -- Each first difference of `Q₁𝐀` is the mean of the translated first differences of `𝐀`.
  have e : gradU ((ChangeOfBase.grid h m k).spacing 0 : ℂ) 1 (firstQ 1 A) = fun q y ↦
      ∑ v, w q v • gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A q
        (up h m (k + 1) 0 (y.cast (nn_succ_succ h m k 0).symm) + v) := by
    funext q y
    have := hQ q ((ChangeOfBase.grid h m (k + 1)).spacing 0) A
      (y.cast (nn_succ_succ h m k 0).symm)
    rwa [Site.cast_cast_symm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← ChangeOfBase.spacing_zero_grid] at this
  rw [pow_succ'] at hA
  rw [e]
  exact HolderBoundOn.sum_smul_of_sum_eq_one (fun q v _ ↦ hw₀ q v) hw
    fun q v _ hv ↦ hA.translate_firstBlock (hr q v hv)

end FirstAverage

end CoreLean.WilsonLoop
