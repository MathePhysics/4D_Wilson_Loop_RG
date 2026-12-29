module

public import Mathlib.Data.ZMod.ValMinAbs
public import CoreLean.WilsonLoop.Core.MomentumDist
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Riemann sums over the momenta of a torus

The momenta of the torus `(ℤ/N)^ι` are the points `2π q̃ / N` of the lattice `(2π/N) ℤ^ι` in the
Brillouin zone, `q̃ ∈ (-N/2, N/2]^ι`.  The mean `N^{-#ι} Σ_{p'} f(p')` of a function over these
momenta, omitting the momenta of a closed countable set `S` which contains the singular points of
`f`, is a Riemann sum of `(2π)^{-#ι} ∫_{[-π, π]^ι} f`, and it converges to it as `N → ∞` when
`f` is continuous off `S` and has singularities of degree `s < #ι` at finitely many points
(Balaban supplement, proof of `lem:infinite-volume`).

## Main definitions

* `CoreLean.WilsonLoop.torusMomentum q`: the momentum `2π q̃ / N ∈ (-π, π]^ι` of a label
  `q : ι → ZMod N`, with the representatives `q̃ = ZMod.valMinAbs q`.
* `CoreLean.WilsonLoop.torusMomenta ι N`: the lattice `(2π/N) ℤ^ι` of the momenta of the torus.
* `CoreLean.WilsonLoop.torusSides A`: the filter of the sides `N → ∞` of the tori of which the
  points of `A` are momenta (`CoreLean.WilsonLoop.torusSides_neBot_iff`: it is not trivial iff
  one torus has them).
* `CoreLean.WilsonLoop.torusStep c`: the step function equal to `c q` on the cell
  `torusMomentum q + [-π/N, π/N)^ι` of each momentum, whose integral is the Riemann sum
  `(2π/N)^#ι Σ_q c q` (`CoreLean.WilsonLoop.integral_torusStep`).
* `CoreLean.WilsonLoop.torusMean S f N`: the mean `N^{-#ι} Σ_{p' ∉ S} f(p')` over the momenta
  of the torus off `S`; it is linear in `f` (`torusMean_add`, `torusMean_smul`).

## Main statements

* `CoreLean.WilsonLoop.mem_range_torusMomentum_iff`: the momenta of the labels are the points of
  `(2π/N) ℤ^ι` in `(-π, π]^ι`.
* `CoreLean.WilsonLoop.exists_torusMomentum_eq_of_mem_torusMomenta`,
  `CoreLean.WilsonLoop.eventually_exists_torusMomentum_eq`: a momentum of one torus which is a
  momentum of another is the momentum of a label of the other, so along `torusSides {p}` the
  labels of momentum `p` persist.
* `CoreLean.WilsonLoop.momentumDist_torusMomentum_pos_iff`: the momentum of a label `q` is
  `≢ 0` modulo `2π` iff `q ≠ 0`.
* `CoreLean.WilsonLoop.tendsto_toLp_two_pi_mul_div_of_tendsto`,
  `CoreLean.WilsonLoop.tendsto_toLp_two_pi_mul_div`: momenta `2πw_K/K` of the tori, with `w_K`
  at bounded distance from `Kx/2π`, tend to `x`.
* `CoreLean.WilsonLoop.torusMomentum_add_zsmul_sub_mem_cubicLattice`: `p_{q' + kq} ≡ p_{q'} + kp_q`
  modulo `2πℤ^ι`.
* `CoreLean.WilsonLoop.tendsto_torusStep_of_continuousAt`: at a point `x` of the open cube at
  which `φ` is continuous, the step functions of `φ` tend to `φ(x)`;
  `CoreLean.WilsonLoop.torusStep_eventually_eq_zero`: off the closed cube they vanish eventually.
* `CoreLean.WilsonLoop.norm_torusStep_indicator_le`: the step functions of a function with
  singularities of degree `s` at the points `-a_k` are dominated by a multiple of
  `Σ_k d(x + a_k)^{-s}`, as a momentum off the singular points is at distance at least `2π/N`
  from them.
* `CoreLean.WilsonLoop.tendsto_torusMean`: the Riemann sums converge to the integral, by
  dominated convergence.

## References

* Balaban supplement, `lem:infinite-volume` and its proof; `prop:top-level` (e) and Step 2 of
  `prop:one-loop-window`, which use it with three singular points and with further omitted
  momenta.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology EuclideanSpace Function
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E]

/-! ### The momenta of a torus -/

section TorusMomentum

variable (ι) in
/-- **The lattice `(2π/N) ℤ^ι` of the momenta of the torus of side `N`**: the momenta
`torusMomentum q` of the labels `q : ι → ZMod N` are its points in `(-π, π]^ι`. -/
noncomputable abbrev torusMomenta (N : ℕ) : AddSubgroup (EuclideanSpace ℝ ι) :=
  cubicLattice ι (π / N)

variable {N : ℕ}

/-- **The momentum `2π q̃ / N` of a label `q : ι → ZMod N`** of the torus of side `N`, with the
representatives `q̃ = ZMod.valMinAbs q` in `(-N/2, N/2]`, so that it lies in `(-π, π]^ι`
(`torusMomentum_mem_cube`), as a point of `EuclideanSpace ℝ ι`; the momenta of the torus are the
points of the lattice `(2π/N) ℤ^ι` (`torusMomentum_mem_torusMomenta`).  For `ι = Fin d` it is
`momentum q` of `Core/Polarisation.lean` (`toLp_momentum`, in
`Core/TorusMomentumPolarisation.lean`). -/
noncomputable def torusMomentum (q : ι → ZMod N) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ 2 * π * (q i).valMinAbs / N

@[simp]
theorem torusMomentum_apply (q : ι → ZMod N) (i : ι) :
    torusMomentum q i = 2 * π * (q i).valMinAbs / N :=
  rfl

/-- The label `0` has the momentum `0`. -/
@[simp]
theorem torusMomentum_zero : torusMomentum (0 : ι → ZMod N) = 0 := by
  ext
  simp

/-- The momenta of the torus of side `N` are points of the lattice `(2π/N) ℤ^ι`. -/
theorem torusMomentum_mem_torusMomenta (q : ι → ZMod N) : torusMomentum q ∈ torusMomenta ι N :=
  mem_cubicLattice.2 fun i ↦ ⟨(q i).valMinAbs, by rw [torusMomentum_apply]; ring⟩

/-- The momenta of the torus lie in the Brillouin zone `[-π, π]^ι`. -/
theorem torusMomentum_mem_cube [NeZero N] (q : ι → ZMod N) : torusMomentum q ∈ cube ι π := by
  intro i
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have h := (q i).valMinAbs_mem_Ioc
  have h₁ : -(N : ℝ) < (q i).valMinAbs * 2 := by exact_mod_cast h.1
  have h₂ : ((q i).valMinAbs : ℝ) * 2 ≤ N := by exact_mod_cast h.2
  rw [torusMomentum_apply, abs_le, le_div_iff₀ hN, div_le_iff₀ hN]
  constructor <;> nlinarith [Real.pi_pos]

/-- Distinct labels have distinct momenta. -/
theorem torusMomentum_injective [NeZero N] : Injective (torusMomentum (ι := ι) (N := N)) := by
  intro q q' h
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  funext i
  have h := congr($h i)
  simp only [torusMomentum_apply, div_left_inj₀ hN, mul_eq_mul_left_iff, Int.cast_inj] at h
  exact ZMod.valMinAbs_inj.1 (h.resolve_right (by positivity))

/-- **The momentum of a label is `≢ 0` modulo `2π` iff the label is not `0`**: on the Brillouin
zone `d(p) = |p|` (`momentumDist_of_mem_cube`), and the momentum determines the label. -/
theorem momentumDist_torusMomentum_pos_iff [Fintype ι] [NeZero N] {q : ι → ZMod N} :
    0 < momentumDist (torusMomentum q) ↔ q ≠ 0 := by
  rw [momentumDist_of_mem_cube (torusMomentum_mem_cube q), norm_pos_iff, ← torusMomentum_zero,
    torusMomentum_injective.ne_iff]

/-- **The momenta of the labels are the points of `(2π/N) ℤ^ι` in `(-π, π]^ι`.** -/
theorem mem_range_torusMomentum_iff [NeZero N] {p : EuclideanSpace ℝ ι} :
    p ∈ range (torusMomentum (ι := ι) (N := N)) ↔
      p ∈ torusMomenta ι N ∧ ∀ i, -π < p i ∧ p i ≤ π := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨torusMomentum_mem_torusMomenta q, fun i ↦ ?_⟩
    have h := (q i).valMinAbs_mem_Ioc
    have h₁ : -(N : ℝ) < (q i).valMinAbs * 2 := by exact_mod_cast h.1
    have h₂ : ((q i).valMinAbs : ℝ) * 2 ≤ N := by exact_mod_cast h.2
    rw [torusMomentum_apply, lt_div_iff₀ hN, div_le_iff₀ hN]
    constructor <;> nlinarith [Real.pi_pos]
  · rintro ⟨hp, hpπ⟩
    choose m hm using mem_cubicLattice.1 hp
    refine ⟨fun i ↦ (m i : ZMod N), ?_⟩
    ext i
    -- `p_i = 2π m_i / N ∈ (-π, π]`, so `m_i ∈ (-N/2, N/2]` is its own representative
    have hpi : p i = 2 * π * m i / N := by rw [← hm i]; field_simp
    have h₁ : -π < 2 * π * m i / N := hpi ▸ (hpπ i).1
    have h₂ : 2 * π * m i / N ≤ π := hpi ▸ (hpπ i).2
    rw [lt_div_iff₀ hN] at h₁
    rw [div_le_iff₀ hN] at h₂
    have hm₁ : -(N : ℝ) < m i * 2 := by nlinarith [Real.pi_pos]
    have hm₂ : (m i : ℝ) * 2 ≤ N := by nlinarith [Real.pi_pos]
    have hval : ((m i : ZMod N)).valMinAbs = m i :=
      (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by exact_mod_cast hm₁, by exact_mod_cast hm₂⟩
    rw [torusMomentum_apply, hval, hpi]

/-- **A momentum of one torus which is a momentum of another is the momentum of a label of the
other**: a point of `(2π/N') ℤ^ι` in `(-π, π]^ι` is the momentum of a label of `(ℤ/N')^ι`
(`mem_range_torusMomentum_iff`). -/
theorem exists_torusMomentum_eq_of_mem_torusMomenta [NeZero N] {N' : ℕ} [NeZero N']
    {q : ι → ZMod N} (h : torusMomentum q ∈ torusMomenta ι N') :
    ∃ q' : ι → ZMod N', torusMomentum q' = torusMomentum q :=
  mem_range_torusMomentum_iff.2 ⟨h, (mem_range_torusMomentum_iff.1 (mem_range_self q)).2⟩

/-- **Every point of the open cube `|x_i| < π - π/N` lies in the cell `p' + [-π/N, π/N)^ι` of a
momentum `p'` of the torus.** -/
theorem exists_sub_torusMomentum_mem_cubeIco [NeZero N] {x : EuclideanSpace ℝ ι}
    (hx : ∀ i, |x i| < π - π / N) :
    ∃ q : ι → ZMod N, x - torusMomentum q ∈ cubeIco ι (π / N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨g, hg, hgx⟩ := exists_add_mem_cubeIco (by positivity : 0 < π / N) x
  choose m hm using fun i ↦ mem_cubicLattice.1 (neg_mem hg) i
  refine ⟨fun i ↦ (m i : ZMod N), ?_⟩
  suffices h : torusMomentum (fun i ↦ (m i : ZMod N)) = -g by
    rwa [h, sub_neg_eq_add, add_comm]
  ext i
  have hxi := hgx i
  have hgi : |(-g) i| < π := by
    rw [PiLp.add_apply, mem_Ico] at hxi
    rw [PiLp.neg_apply, abs_neg]
    have := hx i
    rw [abs_lt] at this ⊢
    constructor <;> linarith
  have hmi : |m i| * 2 < (N : ℤ) := by
    rw [← hm i, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (π / N))] at hgi
    have h := mul_lt_mul_of_pos_right hgi hN
    rw [show |(m i : ℝ)| * (2 * (π / N)) * N = |(m i : ℝ)| * 2 * π by field_simp,
      ← Int.cast_abs] at h
    exact_mod_cast lt_of_mul_lt_mul_right (h.trans_eq (mul_comm _ _)) Real.pi_pos.le
  have hv : ((m i : ZMod N)).valMinAbs = m i := by
    rw [ZMod.valMinAbs_spec]
    have h₁ := le_abs_self (m i)
    have h₂ := neg_abs_le (m i)
    exact ⟨rfl, by omega, by omega⟩
  rw [torusMomentum_apply, hv, ← hm i]
  field_simp

/-- A point of the cell of a momentum of the torus lies in `[-2π, 2π]^ι`. -/
theorem mem_cube_of_sub_torusMomentum_mem_cubeIco [NeZero N] {x : EuclideanSpace ℝ ι}
    {q : ι → ZMod N} (hx : x - torusMomentum q ∈ cubeIco ι (π / N)) : x ∈ cube ι (2 * π) :=
  fun i ↦ by
    have h₁ := cubeIco_subset_cube hx i
    have h₂ := torusMomentum_mem_cube q i
    have h₃ : π / N ≤ π :=
      div_le_self Real.pi_pos.le (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
    rw [PiLp.sub_apply] at h₁
    calc |x i| = |(x i - torusMomentum q i) + torusMomentum q i| := by rw [sub_add_cancel]
      _ ≤ |x i - torusMomentum q i| + |torusMomentum q i| := abs_add_le _ _
      _ ≤ 2 * π := by linarith

/-- **The momentum of a label is that of any integer representative modulo `2πℤ^ι`**: if
`v ∈ ℤ^ι` represents `q`, then `2πv/N - p_q ∈ 2πℤ^ι`. -/
theorem toLp_sub_torusMomentum_mem_cubicLattice [NeZero N] {q : ι → ZMod N} {v : ι → ℤ}
    (hv : ∀ i, (v i : ZMod N) = q i) :
    WithLp.toLp 2 (fun i ↦ 2 * π * v i / N) - torusMomentum q ∈ cubicLattice ι π := by
  refine mem_cubicLattice.2 fun i ↦ ?_
  obtain ⟨m, hm⟩ : (N : ℤ) ∣ v i - (q i).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hv, ZMod.coe_valMinAbs, sub_self]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h : (v i : ℝ) - (q i).valMinAbs = N * m := by exact_mod_cast hm
  refine ⟨m, ?_⟩
  simp only [PiLp.sub_apply, torusMomentum_apply]
  rw [div_sub_div_same, ← mul_sub, h]
  field_simp

/-- **The momentum of `q' + kq` is `p_{q'} + k p_q` modulo `2πℤ^ι`**: the momenta of the labels
are additive modulo the lattice. -/
theorem torusMomentum_add_zsmul_sub_mem_cubicLattice [NeZero N] (q' q : ι → ZMod N) (k : ℤ) :
    torusMomentum (q' + k • q) - (torusMomentum q' + k • torusMomentum q) ∈
      cubicLattice ι π := by
  have h := toLp_sub_torusMomentum_mem_cubicLattice (q := q' + k • q)
    (v := fun i ↦ (q' i).valMinAbs + k * (q i).valMinAbs) fun i ↦ by simp
  rw [← neg_mem_iff, neg_sub]
  convert h using 2
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, torusMomentum_apply, Int.cast_add, Int.cast_mul,
    zsmul_eq_mul]
  ring

/-- **The momentum of a sum of labels is the sum of the momenta modulo `2πℤ^ι`**:
`p_{q + q'} - (p_q + p_{q'}) ∈ 2πℤ^ι`. -/
theorem torusMomentum_add_sub_mem_cubicLattice [NeZero N] (q q' : ι → ZMod N) :
    torusMomentum (q + q') - (torusMomentum q + torusMomentum q') ∈ cubicLattice ι π := by
  simpa using torusMomentum_add_zsmul_sub_mem_cubicLattice q q' 1

/-- **Momenta of growing tori near a given momentum**: if the sides `K_a` of the tori tend to
infinity along a filter and the integer vectors `w_a` stay at bounded distance from `K_a x / 2π`,
the momenta `2π w_a / K_a` of the tori tend to `x`. -/
theorem tendsto_toLp_two_pi_mul_div_of_tendsto {α : Type*} {l : Filter α} {K : α → ℕ}
    (hK : Tendsto K l atTop) {x : EuclideanSpace ℝ ι} {C : ℝ} {w : α → ι → ℤ}
    (hw : ∀ a i, |(w a i : ℝ) - K a * x i / (2 * π)| ≤ C) :
    Tendsto (fun a ↦ WithLp.toLp 2 fun i ↦ 2 * π * w a i / K a) l (𝓝 x) := by
  rw [← WithLp.toLp_ofLp 2 x]
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i ↦ ?_)
  have hK' : Tendsto (fun a ↦ 2 * π * C / (K a : ℝ)) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * π * C)).comp hK
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hK')
  filter_upwards [hK.eventually_gt_atTop 0] with a ha
  have hK0 : (0 : ℝ) < K a := Nat.cast_pos.2 ha
  rw [Real.norm_eq_abs, show 2 * π * w a i / K a - x.ofLp i =
    2 * π / K a * ((w a i : ℝ) - K a * x i / (2 * π)) by field_simp, abs_mul,
    abs_of_pos (by positivity)]
  calc 2 * π / K a * |(w a i : ℝ) - K a * x i / (2 * π)| ≤ 2 * π / K a * C :=
        mul_le_mul_of_nonneg_left (hw a i) (by positivity)
    _ = 2 * π * C / K a := by ring

/-- **Momenta of the tori near a given momentum**: if the integer vectors `w_K` stay at bounded
distance from `K x / 2π`, the momenta `2π w_K / K` of the tori tend to `x` as `K → ∞`
(`tendsto_toLp_two_pi_mul_div_of_tendsto`). -/
theorem tendsto_toLp_two_pi_mul_div {x : EuclideanSpace ℝ ι} {C : ℝ} {w : ℕ+ → ι → ℤ}
    (hw : ∀ K i, |(w K i : ℝ) - K * x i / (2 * π)| ≤ C) :
    Tendsto (fun K : ℕ+ ↦ WithLp.toLp 2 fun i ↦ 2 * π * w K i / K) atTop (𝓝 x) :=
  tendsto_toLp_two_pi_mul_div_of_tendsto tendsto_PNat_val_atTop_atTop hw

end TorusMomentum

/-! ### The sides of the tori -/

section TorusSides

/-- **The sides `N → ∞` of the tori of which the points of `A` are momenta**: the filter
`atTop ⊓ 𝓟 {N | A ⊆ (2π/N) ℤ^ι}` on `ℕ+` along which the limits of `lem:infinite-volume` are
taken (Balaban supplement; with `A = {p}`, "as `N → ∞` through the `N` with
`p ∈ (2π/N) ℤ^d`").  It is `⊥` if no torus has the points of `A` among its momenta, and not
otherwise (`torusSides_neBot`). -/
def torusSides (A : Set (EuclideanSpace ℝ ι)) : Filter ℕ+ :=
  atTop ⊓ 𝓟 {N : ℕ+ | A ⊆ torusMomenta ι N}

/-- `torusSides A` is countably generated, so that its limits are limits of sequences. -/
instance (A : Set (EuclideanSpace ℝ ι)) : (torusSides A).IsCountablyGenerated := by
  unfold torusSides
  infer_instance

/-- Along `torusSides A` the sides tend to infinity. -/
theorem torusSides_le_atTop (A : Set (EuclideanSpace ℝ ι)) : torusSides A ≤ atTop :=
  inf_le_left

/-- Along `torusSides A` the points of `A` are momenta of the tori. -/
theorem eventually_subset_torusMomenta (A : Set (EuclideanSpace ℝ ι)) :
    ∀ᶠ N : ℕ+ in torusSides A, A ⊆ torusMomenta ι N :=
  inf_le_right (a := atTop) (mem_principal_self _)

/-- If the points of `A` lie in the subgroup generated by those of `B`, the tori which have the
points of `B` among their momenta have those of `A`. -/
theorem torusSides_le_of_subset_closure {A B : Set (EuclideanSpace ℝ ι)}
    (h : A ⊆ AddSubgroup.closure B) : torusSides B ≤ torusSides A :=
  inf_le_inf_left _ (principal_mono.2 fun _ hN ↦ h.trans ((AddSubgroup.closure_le _).2 hN))

/-- **`torusSides` is antitone**: the tori which have the points of `B` among their momenta have
those of `A ⊆ B`. -/
theorem torusSides_anti {A B : Set (EuclideanSpace ℝ ι)} (h : A ⊆ B) :
    torusSides B ≤ torusSides A :=
  torusSides_le_of_subset_closure (h.trans AddSubgroup.subset_closure)

/-- **`torusSides A` is not trivial** if the points of `A` are momenta of one torus, of side
`N₀`: they are momenta of the tori of the sides `m N₀`. -/
theorem torusSides_neBot {A : Set (EuclideanSpace ℝ ι)} {N₀ : ℕ+}
    (hA : A ⊆ torusMomenta ι N₀) : (torusSides A).NeBot := by
  refine frequently_mem_iff_neBot.1 (frequently_atTop.2 fun m ↦
    ⟨N₀ * m, le_mul_of_one_le_left' one_le, fun x hx ↦ ?_⟩)
  have h := cubicLattice_le_cubicLattice_div_natCast (ι := ι) (a := π / N₀) (m : ℕ) (hA hx)
  rw [div_div] at h
  simpa [torusMomenta] using h

/-- `torusSides A` is `⊥` if no torus has the points of `A` among its momenta. -/
theorem torusSides_eq_bot {A : Set (EuclideanSpace ℝ ι)}
    (hA : ∀ N : ℕ+, ¬A ⊆ torusMomenta ι N) : torusSides A = ⊥ := by
  have h : {N : ℕ+ | A ⊆ torusMomenta ι N} = ∅ := Set.eq_empty_iff_forall_notMem.2 hA
  rw [torusSides, h, principal_empty, inf_bot_eq]

/-- **`torusSides A` is not trivial iff some torus has the points of `A` among its momenta.** -/
theorem torusSides_neBot_iff {A : Set (EuclideanSpace ℝ ι)} :
    (torusSides A).NeBot ↔ ∃ N : ℕ+, A ⊆ torusMomenta ι N := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hN⟩ ↦ torusSides_neBot hN⟩
  by_contra hA
  exact h.ne (torusSides_eq_bot fun N hN ↦ hA ⟨N, hN⟩)

/-- **`torusSides {p}` is not trivial** if `p` is a momentum of some torus. -/
theorem torusSides_singleton_neBot {p : EuclideanSpace ℝ ι}
    (hp : p ∈ ⋃ N : ℕ+, (torusMomenta ι N : Set (EuclideanSpace ℝ ι))) :
    (torusSides {p}).NeBot :=
  torusSides_neBot_iff.2 <| by simpa using hp

/-- **Along `torusSides {p}` the momentum `p` of a label is the momentum of a label of each
torus** (`exists_torusMomentum_eq_of_mem_torusMomenta`). -/
theorem eventually_exists_torusMomentum_eq {N : ℕ} [NeZero N] (q : ι → ZMod N) :
    ∀ᶠ N' : ℕ+ in torusSides {torusMomentum q},
      ∃ q' : ι → ZMod N', torusMomentum q' = torusMomentum q :=
  (eventually_subset_torusMomenta _).mono fun _ h ↦
    exists_torusMomentum_eq_of_mem_torusMomenta (h rfl)

end TorusSides

/-! ### The step function of a function of the momenta -/

section Step

variable [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]

/-- **The step function of `c`**, equal to `c q` on the cell `torusMomentum q + [-π/N, π/N)^ι` of
each momentum of the torus and to `0` off the cells; its integral is the Riemann sum
`(2π/N)^#ι Σ_q c q` (`integral_torusStep`). -/
noncomputable def torusStep (c : (ι → ZMod N) → E) (x : EuclideanSpace ℝ ι) : E :=
  ∑ q, ((· - torusMomentum q) ⁻¹' cubeIco ι (π / N)).indicator (fun _ ↦ c q) x

/-- On the cell of the momentum of `q` the step function is `c q`: the cells are disjoint. -/
theorem torusStep_eq_of_mem (c : (ι → ZMod N) → E) {x : EuclideanSpace ℝ ι} {q : ι → ZMod N}
    (hx : x - torusMomentum q ∈ cubeIco ι (π / N)) : torusStep c x = c q := by
  have hN : (0 : ℝ) < π / N := div_pos Real.pi_pos (Nat.cast_pos.2 (NeZero.pos N))
  rw [torusStep, Finset.sum_eq_single q _ (by simp)]
  · exact indicator_of_mem (s := (· - torusMomentum q) ⁻¹' _) hx _
  · intro q' _ hq'
    refine indicator_of_notMem (s := (· - torusMomentum q') ⁻¹' _) (fun h ↦ hq' ?_) _
    exact torusMomentum_injective (eq_of_sub_mem_cubeIco hN (torusMomentum_mem_torusMomenta q')
      (torusMomentum_mem_torusMomenta q) h hx)

/-- Off the cells the step function vanishes. -/
theorem torusStep_eq_zero (c : (ι → ZMod N) → E) {x : EuclideanSpace ℝ ι}
    (hx : ∀ q : ι → ZMod N, x - torusMomentum q ∉ cubeIco ι (π / N)) : torusStep c x = 0 :=
  Finset.sum_eq_zero fun q _ ↦ indicator_of_notMem (s := (· - torusMomentum q) ⁻¹' _) (hx q) _

omit [DecidableEq ι] [NeZero N] in
/-- A constant on a cell is integrable. -/
theorem integrable_indicator_preimage_sub_cubeIco (g : EuclideanSpace ℝ ι) (e : E) :
    Integrable (((· - g) ⁻¹' cubeIco ι (π / N)).indicator fun _ ↦ e) :=
  (integrableOn_const (by rw [volume_preimage_sub_cubeIco]; finiteness)).integrable_indicator
    (measurableSet_preimage_sub_cubeIco g)

/-- The step function is integrable. -/
theorem integrable_torusStep (c : (ι → ZMod N) → E) : Integrable (torusStep c) :=
  integrable_finsetSum _ fun _ _ ↦ integrable_indicator_preimage_sub_cubeIco _ _

/-- **The integral of the step function is the Riemann sum** `(2π/N)^#ι Σ_q c q`. -/
theorem integral_torusStep [NormedSpace ℝ E] [CompleteSpace E] (c : (ι → ZMod N) → E) :
    ∫ x, torusStep c x = (2 * π / N) ^ Fintype.card ι • ∑ q, c q := by
  simp_rw [torusStep]
  rw [integral_finsetSum _ fun q _ ↦ integrable_indicator_preimage_sub_cubeIco _ _,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_preimage_sub_cubeIco _), measureReal_def,
    volume_preimage_sub_cubeIco, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    mul_div_assoc]

omit [NeZero N] in
/-- **The step functions converge at a point of continuity in the open cube**: if
`|x_i| < π` for all `i` and `φ` is continuous at `x`, the step function of `φ` on the momenta of
the torus of side `N` tends to `φ(x)` as `N → ∞`, the momentum of the cell of `x` tending to
`x`. -/
theorem tendsto_torusStep_of_continuousAt {φ : EuclideanSpace ℝ ι → E} {x : EuclideanSpace ℝ ι}
    (hx : ∀ i, |x i| < π) (hφ : ContinuousAt φ x) :
    Tendsto (fun N : ℕ+ ↦ torusStep (fun q : ι → ZMod N ↦ φ (torusMomentum q)) x) atTop
      (𝓝 (φ x)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat π).comp tendsto_PNat_val_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hφ ε hε
  have hsmall : ∀ᶠ N : ℕ+ in atTop,
      π / (N : ℕ) * √(Fintype.card ι : ℝ) < δ ∧ ∀ i, |x i| < π - π / (N : ℕ) := by
    refine ((h.mul_const _).eventually (gt_mem_nhds (by simpa using hδ))).and
      (eventually_all.2 fun i ↦ ?_)
    filter_upwards [h.eventually (gt_mem_nhds (sub_pos.2 (hx i)))] with N hN
    simp only [comp_apply] at hN
    linarith
  filter_upwards [hsmall] with N ⟨h₁, h₂⟩
  obtain ⟨q, hq⟩ := exists_sub_torusMomentum_mem_cubeIco h₂
  rw [torusStep_eq_of_mem _ hq]
  refine hδε ?_
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  exact (mem_closedBall_zero_iff.1 (cube_subset_closedBall (cubeIco_subset_cube hq))).trans_lt h₁

omit [NeZero N] in
/-- **Off the closed cube the step functions vanish eventually**: if `π < |x_i|` for some `i`,
then for `N` large `x` lies in no cell. -/
theorem torusStep_eventually_eq_zero {x : EuclideanSpace ℝ ι} (hx : ∃ i, π < |x i|) :
    ∀ᶠ N : ℕ+ in atTop, ∀ c : (ι → ZMod N) → E, torusStep c x = 0 := by
  obtain ⟨i, hi⟩ := hx
  filter_upwards [((tendsto_const_div_atTop_nhds_zero_nat π).comp
    tendsto_PNat_val_atTop_atTop).eventually (gt_mem_nhds (sub_pos.2 hi))] with N hN c
  refine torusStep_eq_zero _ fun q hq ↦ ?_
  have h₃ := cubeIco_subset_cube hq i
  have h₄ := torusMomentum_mem_cube q i
  rw [PiLp.sub_apply] at h₃
  have : |x i| ≤ |x i - torusMomentum q i| + |torusMomentum q i| := by
    simpa using abs_add_le (x i - torusMomentum q i) (torusMomentum q i)
  simp only [comp_apply] at hN
  linarith

end Step

/-! ### The mean over the momenta of a torus and its limit -/

section Mean

variable [Fintype ι] [DecidableEq ι] [NormedSpace ℝ E] {N : ℕ} [NeZero N]

/-- **The mean `N^{-#ι} Σ_{p' ∉ S} f(p')` of `f` over the momenta `p'` of the torus of side `N`
off `S`** (Balaban supplement, `Π^N` before `lem:infinite-volume`, with `S` the omitted
momenta). -/
noncomputable def torusMean (S : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → E) (N : ℕ)
    [NeZero N] : E :=
  ((N : ℝ) ^ Fintype.card ι)⁻¹ • ∑ q : ι → ZMod N, Sᶜ.indicator f (torusMomentum q)

/-- The mean over the momenta is additive in the function. -/
theorem torusMean_add (S : Set (EuclideanSpace ℝ ι)) (f g : EuclideanSpace ℝ ι → E) (N : ℕ)
    [NeZero N] : torusMean S (f + g) N = torusMean S f N + torusMean S g N := by
  simp only [torusMean, Set.indicator_add', Pi.add_apply, Finset.sum_add_distrib, smul_add]

/-- The mean over the momenta commutes with the scalars. -/
theorem torusMean_smul {R : Type*} [Monoid R] [DistribMulAction R E] [SMulCommClass ℝ R E]
    (S : Set (EuclideanSpace ℝ ι)) (c : R) (f : EuclideanSpace ℝ ι → E) (N : ℕ) [NeZero N] :
    torusMean S (c • f) N = c • torusMean S f N := by
  simp only [torusMean, Pi.smul_def, Set.indicator_const_smul, ← Finset.smul_sum]
  exact smul_comm _ c _

/-- The mean over the momenta is `(2π)^{-#ι}` times the integral of the step function of the
summands. -/
theorem torusMean_eq_smul_integral [CompleteSpace E] (S : Set (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → E) (N : ℕ) [NeZero N] :
    torusMean S f N = ((2 * π) ^ Fintype.card ι)⁻¹ •
      ∫ x, torusStep (N := N) (fun q ↦ Sᶜ.indicator f (torusMomentum q)) x := by
  rw [integral_torusStep, smul_smul, torusMean, div_pow, inv_mul_eq_div,
    div_div_cancel_left₀ (pow_ne_zero _ (by positivity))]

omit [NormedSpace ℝ E] in
/-- **The domination of the step functions** of `f` off `S`: if `f` has singularities of degree
`s ≥ 0` at the points `-a_k`, `‖f(p')‖ ≤ C Σ_k d(p' + a_k)^{-s}` on the Brillouin zone off `S`,
`S` contains the singular points, and the `a_k` are momenta of the torus, then the step function
is at most `max C 0 (1 + √#ι)^s Σ_k d(x + a_k)^{-s}` on `[-2π, 2π]^ι` and vanishes off it. -/
theorem norm_torusStep_indicator_le {S : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → E}
    {κ : Type*} {K : Finset κ} {a : κ → EuclideanSpace ℝ ι} {s C : ℝ} (hs₀ : 0 ≤ s)
    (hSK : ∀ q ∉ S, ∀ k ∈ K, 0 < momentumDist (q + a k))
    (hK : ∀ k ∈ K, a k ∈ torusMomenta ι N)
    (hf : ∀ q ∈ cube ι π, q ∉ S → ‖f q‖ ≤ C * ∑ k ∈ K, momentumDist (q + a k) ^ (-s))
    {x : EuclideanSpace ℝ ι} (hx : ∀ k ∈ K, 0 < momentumDist (x + a k)) :
    ‖torusStep (N := N) (fun q ↦ Sᶜ.indicator f (torusMomentum q)) x‖ ≤
      (cube ι (2 * π)).indicator (fun x ↦ max C 0 * (1 + √(Fintype.card ι : ℝ)) ^ s *
        ∑ k ∈ K, momentumDist (x + a k) ^ (-s)) x := by
  have hnn (y : EuclideanSpace ℝ ι) : 0 ≤ ∑ k ∈ K, momentumDist (y + a k) ^ (-s) :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _
  have hbound : 0 ≤ (cube ι (2 * π)).indicator (fun x ↦ max C 0 *
      (1 + √(Fintype.card ι : ℝ)) ^ s * ∑ k ∈ K, momentumDist (x + a k) ^ (-s)) x :=
    indicator_nonneg (fun y _ ↦ mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity))
      (hnn y)) x
  by_cases hcell : ∃ q : ι → ZMod N, x - torusMomentum q ∈ cubeIco ι (π / N)
  swap
  · rw [torusStep_eq_zero _ (not_exists.1 hcell), norm_zero]
    exact hbound
  obtain ⟨q, hq⟩ := hcell
  rw [torusStep_eq_of_mem _ hq]
  set g := torusMomentum q
  by_cases hgS : g ∈ S
  · rw [indicator_of_notMem (notMem_compl_iff.2 hgS), norm_zero]
    exact hbound
  rw [indicator_of_mem hgS, indicator_of_mem (mem_cube_of_sub_torusMomentum_mem_cubeIco hq)]
  have hgx (k : κ) (hk : k ∈ K) : momentumDist (g + a k) ^ (-s) ≤
      (1 + √(Fintype.card ι : ℝ)) ^ s * momentumDist (x + a k) ^ (-s) :=
    rpow_neg_momentumDist_le_of_sub_mem_cubeIco hs₀
      (add_mem (torusMomentum_mem_torusMomenta q) (hK k hk)) (hSK g hgS k hk) (hx k hk)
      (by rwa [add_sub_add_right_eq_sub])
  calc ‖f g‖ ≤ C * ∑ k ∈ K, momentumDist (g + a k) ^ (-s) :=
        hf g (torusMomentum_mem_cube q) hgS
    _ ≤ max C 0 * ∑ k ∈ K, momentumDist (g + a k) ^ (-s) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn g)
    _ ≤ max C 0 * ∑ k ∈ K, (1 + √(Fintype.card ι : ℝ)) ^ s * momentumDist (x + a k) ^ (-s) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hgx) (le_max_right _ _)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- **The Riemann sums over the momenta of the tori converge to the integral** (Balaban
supplement, proof of `lem:infinite-volume`, in the form used in `prop:top-level` (e) and Step 2 of
`prop:one-loop-window`): let `f` be continuous off a closed countable set `S` and have
singularities of degree `0 ≤ s < #ι` at the points `-a_k`, `k ∈ K`, contained in `S`,
`‖f(p')‖ ≤ C Σ_k d(p' + a_k)^{-s}` on the Brillouin zone off `S`.  Then the mean
`N^{-#ι} Σ_{p' ∉ S} f(p')` over the momenta of the torus of side `N` tends to
`(2π)^{-#ι} ∫_{[-π, π]^ι} f` as `N → ∞` through the `N` of which the `a_k` are momenta
(`torusSides`). -/
theorem tendsto_torusMean [CompleteSpace E] {S : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → E} {κ : Type*} {K : Finset κ} {a : κ → EuclideanSpace ℝ ι}
    {s C : ℝ} (hs₀ : 0 ≤ s) (hs : s < Fintype.card ι) (hS : IsClosed S) (hSc : S.Countable)
    (hSK : ∀ q ∉ S, ∀ k ∈ K, 0 < momentumDist (q + a k)) (hfc : ∀ q ∉ S, ContinuousAt f q)
    (hf : ∀ q ∈ cube ι π, q ∉ S → ‖f q‖ ≤ C * ∑ k ∈ K, momentumDist (q + a k) ^ (-s)) :
    Tendsto (fun N : ℕ+ ↦ torusMean S f N)
      (torusSides (a '' K))
      (𝓝 (((2 * π) ^ Fintype.card ι)⁻¹ • ∫ x in cube ι π, f x)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by exact_mod_cast hs₀.trans_lt hs)
  simp_rw [torusMean_eq_smul_integral, ← integral_indicator measurableSet_cube]
  refine (tendsto_integral_filter_of_dominated_convergence ((cube ι (2 * π)).indicator
    fun x ↦ max C 0 * (1 + √(Fintype.card ι : ℝ)) ^ s *
      ∑ k ∈ K, momentumDist (x + a k) ^ (-s)) ?_ ?_ ?_ ?_).const_smul _
  · exact .of_forall fun N ↦ (integrable_torusStep _).aestronglyMeasurable
  · filter_upwards [eventually_subset_torusMomenta (a '' K)] with N hN
    filter_upwards [(eventually_all_finset K).2 fun k _ ↦ ae_momentumDist_add_pos (a k)] with x hx
    exact norm_torusStep_indicator_le hs₀ hSK (fun k hk ↦ hN (mem_image_of_mem a hk)) hf hx
  · exact IntegrableOn.integrable_indicator (((locallyIntegrable_sum_rpow_neg_momentumDist_add hs
      K a).integrableOn_isCompact isCompact_cube).const_mul _) measurableSet_cube
  filter_upwards [compl_mem_ae_iff.2 (volume_frontier_cube (ι := ι) (a := π)),
    compl_mem_ae_iff.2 (hSc.measure_zero volume)] with x hxf hxS
  refine Tendsto.mono_left ?_ (torusSides_le_atTop _)
  rw [mem_compl_iff, ← mem_compl_iff, compl_frontier_eq_union_interior, interior_compl,
    isCompact_cube.isClosed.closure_eq, interior_cube] at hxf
  rcases hxf with hx | hx
  · rw [indicator_of_mem (fun i ↦ (hx i).le), ← indicator_of_mem hxS f]
    exact tendsto_torusStep_of_continuousAt hx ((hfc x hxS).congr (Filter.eventuallyEq_of_mem
      (hS.isOpen_compl.mem_nhds hxS) fun y hy ↦ (indicator_of_mem hy f).symm))
  · rw [indicator_of_notMem hx]
    obtain ⟨i, hi⟩ : ∃ i, π < |x i| := by simpa [mem_cube] using hx
    exact tendsto_const_nhds.congr'
      ((torusStep_eventually_eq_zero ⟨i, hi⟩).mono fun N h ↦ (h _).symm)

end Mean

end CoreLean.WilsonLoop
