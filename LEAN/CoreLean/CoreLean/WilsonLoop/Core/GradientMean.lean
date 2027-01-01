module

public import CoreLean.WilsonLoop.Core.FirstAverageRows
public import CoreLean.WilsonLoop.Core.RegularAverages

/-!
# A transported mean of fine forward differences

## Main definitions and statements

* `gradMean` transports the fine differences back to the block centre. At the trivial
  configuration `Dfw_Qstep_one_eq_gradMean` identifies it with the coarse difference of `Qstep`.
* `gradMean_one_eq_smul`, `norm_Dfw_sub_gradMean_eq` and `Dfw_one_Qstep_one_eq_smul_gradMean`
  change the spacing.
* `gradMean_congr`, `gradMean_gauge` and `norm_gradMean_le` give locality, gauge covariance
  and the supremum bound.
* `IsRegularAverage.holderBoundOn_gradMean` gives the Hölder bound with the transports of
  the averaged field.

## Implementation notes

We use one staircase to each integer offset in place of the average over the concatenated
paths to the same sample in Supplement `lem:regular-averages` (ii). This choice commutes with
translation. The bound on the length uses the sum of the four absolute offsets, while
locality uses their maximum. Both estimates allow coincident directions.

## References

* Supplement `lem:two-lattice-current` (ii), `lem:regular-averages` (i) and (ii),
  `eq:translated-transports`.
* Core `eq:forward-difference`, `lem:covariance` (ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean.MultiscaleAverages

open Finset LatticePaths Blocks BlockPaths WilsonLoop BlockHolonomies

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)
local notation "L" => (2 * h + 1 : ℕ)

/-- The staircase version of the mean `G(y)` in Supplement `lem:regular-averages` (ii).
The component `ν` is differenced along `κ` at spacing `a`. -/
def gradMean (a : ℂ) (V : Config N Fine) (A : Form1 N Fine) (κ ν : Fin 4) (y : Site Coarse) :
    Mat :=
  (#(gradSamples h) : ℂ)⁻¹ • ∑ s ∈ gradSamples h,
    Ad (V.hol (stair (up h m k j y) (gradOffset ν κ s) [0, 1, 2, 3] 0))
      (Dfw a V κ (A ν) (ofs (up h m k j y) (gradOffset ν κ s)))

/-- The coarse difference at the trivial configuration is the fine gradient mean
(Supplement `lem:two-lattice-current` (ii)). -/
theorem Dfw_Qstep_one_eq_gradMean (hj : j < k) (a : ℂ) (A : Form1 N Fine) (κ ν : Fin 4)
    (y : Site Coarse) :
    Dfw ((L : ℂ) * a) 1 κ (Qstep h m k j 1 A ν) y = gradMean a 1 A κ ν y := by
  rw [Dfw_Qstep_one_eq_sum_gradOffset hj]
  simp only [gradMean, Config.hol_one, Ad_one]

/-- The mean at spacing one is `a` times the mean at spacing `a`
(Supplement `lem:regular-averages` (ii)). -/
theorem gradMean_one_eq_smul {a : ℂ} (ha : a ≠ 0) (V : Config N Fine) (A : Form1 N Fine)
    (κ ν : Fin 4) (y : Site Coarse) : gradMean 1 V A κ ν y = a • gradMean a V A κ ν y := by
  simp only [gradMean, WalkLocal.Dfw_one_eq ha, Ad_smul, smul_sum, smul_comm a]

/-- The distance of a coarse difference at spacing `La` from the mean at spacing `a`, in terms of
the two at spacing one (Supplement `lem:regular-averages` (ii)). -/
theorem norm_Dfw_sub_gradMean_eq {a : ℂ} (ha : a ≠ 0) (V : Config N Fine) (V' : Config N Coarse)
    (A : Form1 N Fine) (f : Form0 N Coarse) (κ ν : Fin 4) (y : Site Coarse) :
    ‖Dfw ((L : ℂ) * a) V' κ f y - gradMean a V A κ ν y‖ =
      ‖Dfw 1 V' κ f y - (L : ℂ) • gradMean 1 V A κ ν y‖ / (L * ‖a‖) := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * h)
  have hn : 0 < (L : ℝ) * ‖a‖ :=
    mul_pos (by exact_mod_cast Nat.succ_pos (2 * h)) (norm_pos_iff.mpr ha)
  rw [WalkLocal.Dfw_one_eq (mul_ne_zero hL ha), gradMean_one_eq_smul ha, smul_smul, ← smul_sub,
    norm_smul, norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ hn.ne']

/-- At spacing one and the trivial configuration the coarse difference is `L` times the mean
(Supplement `lem:two-lattice-current` (ii)). -/
theorem Dfw_one_Qstep_one_eq_smul_gradMean (hj : j < k) (A : Form1 N Fine) (κ ν : Fin 4)
    (y : Site Coarse) :
    Dfw 1 1 κ (Qstep h m k j 1 A ν) y = (L : ℂ) • gradMean 1 1 A κ ν y := by
  rw [← Dfw_Qstep_one_eq_gradMean hj, mul_one, WalkLocal.Dfw_one_eq
    (show (L : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (2 * h))]

/-- The offsets have ℓ¹-length at most `4L` and ℓ∞-length at most `5h`
(Supplement `lem:regular-averages` (ii), `eq:translated-transports`). -/
theorem gradOffset_bounds {ν κ : Fin 4} {s : Pts h × ℕ × ℕ} (hs : s ∈ gradSamples h) :
    ∑ σ, (gradOffset ν κ s σ).natAbs ≤ 4 * (2 * h + 1) ∧
      ∀ σ, (gradOffset ν κ s σ).natAbs ≤ 5 * h := by
  obtain ⟨hp, hq⟩ := mem_product.mp (mem_product.mp hs).2
  have hp' := mem_range.mp hp
  have hq' := mem_range.mp hq
  have bound (σ : Fin 4) : (gradOffset ν κ s σ).natAbs ≤
      h + (if σ = ν then s.2.1 else 0) + (if σ = κ then s.2.2 else 0) := by
    have := offP_inM h s.1 σ
    simp only [gradOffset, Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  constructor
  · refine (sum_le_sum fun σ _ ↦ bound σ).trans ?_
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  · intro σ
    exact (bound σ).trans (by split_ifs <;> omega)

/-- Both ends of each staircase bond stay within `5h` of the starting site
(Supplement `lem:regular-averages` (ii)). -/
theorem gradSample_stair_mem {n : ℕ} [NeZero n] (z : Site n) {ν κ : Fin 4} {s : Pts h × ℕ × ℕ}
    (hs : s ∈ gradSamples h) {b : Bond n}
    (hb : b ∈ stair z (gradOffset ν κ s) [0, 1, 2, 3] 0) :
    b.site ∈ siteBox z (5 * h) ∧ b.plus ∈ siteBox z (5 * h) := by
  have hm : AxialReference.InM (5 * h) (gradOffset ν κ s) := by
    intro σ
    have := (gradOffset_bounds (ν := ν) (κ := κ) hs).2 σ
    omega
  obtain ⟨v, w, hv, hw, he, he'⟩ :=
    RegularAverages.stair_ends z z 0 _ (ofs_zero z).symm hm _ (by decide) b hb
  have mem {v : Fin 4 → ℤ} (hv : AxialReference.InM (5 * h) v) :
      ofs z v ∈ siteBox z (5 * h) :=
    mem_siteBox.mpr (GridMaps.dinf_ofs_self_le z fun σ ↦ abs_le.mpr (hv σ))
  rw [he, he', zero_add, zero_add]
  exact ⟨mem hv, mem hw⟩

section Local

variable {V V' : Config N (nn h m k j)} {A A' : Form1 N (nn h m k j)}
  {κ ν : Fin 4} {y : Site (nn h m k (j + 1))}

/-- Locality of the mean in Supplement `lem:regular-averages` (ii). The configuration is read
on bonds inside the box. For the form the box bounds the first ends, since when `κ = ν` a
second end can be `5h + 2` steps away. -/
theorem gradMean_congr (a : ℂ)
    (hV : EqOnBondsIn (siteBox (up h m k j y) (5 * h + 1)) V V')
    (hA : ∀ x ∈ siteBox (up h m k j y) (5 * h + 1), A ν x = A' ν x) :
    gradMean a V A κ ν y = gradMean a V' A' κ ν y := by
  unfold gradMean
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  have hsub := siteBox_mono (up h m k j y) (Nat.le_succ (5 * h))
  have he := Config.hol_congr hV (γ := stair (up h m k j y) (gradOffset ν κ s) [0, 1, 2, 3] 0)
    fun _ hb ↦ (gradSample_stair_mem _ hs hb).imp (@hsub _) (@hsub _)
  set x := ofs (up h m k j y) (gradOffset ν κ s)
  have hx : dinf x (up h m k j y) ≤ 5 * h := by
    refine GridMaps.dinf_ofs_self_le _ fun σ ↦ ?_
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (gradOffset_bounds (ν := ν) (κ := κ) hs).2 σ
  have hx₀ := hsub (mem_siteBox.mpr hx)
  have hx₁ : x + unit Fine κ ∈ siteBox (up h m k j y) (5 * h + 1) := by
    apply mem_siteBox.mpr
    exact (dinf_triangle _ x _).trans ((Nat.add_le_add (dinf_add_unit x κ) hx).trans_eq
      (Nat.add_comm _ _))
  have hv : V κ x = V' κ x := hV (κ, x) (mem_bondsIn.mpr ⟨hx₀, hx₁⟩)
  rw [he, Dfw, Dfw, hv, hA x hx₀, hA _ hx₁]

/-- Local gauge covariance of the mean in Supplement `lem:regular-averages` (ii), with the
form transformed at the first ends as in Core `lem:covariance` (ii). -/
theorem gradMean_gauge (a : ℂ) (u : Site Fine → GLN)
    (hV : EqOnBondsIn (siteBox (up h m k j y) (5 * h + 1)) (V.gauge u) V')
    (hA : ∀ x ∈ siteBox (up h m k j y) (5 * h + 1), A' ν x = Ad (u x) (A ν x)) :
    gradMean a V' A' κ ν y = Ad (u (up h m k j y)) (gradMean a V A κ ν y) := by
  rw [← gradMean_congr (A := AdF1 u A) (κ := κ) (ν := ν) a hV (fun x hx ↦ (hA x hx).symm)]
  unfold gradMean
  rw [Ad_smul, Ad_sum]
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  obtain ⟨hc, he⟩ := chain_endpt_stair (up h m k j y) (gradOffset ν κ s) [0, 1, 2, 3] 0
  rw [ofs_zero] at hc he
  rw [zero_add, offs_perm _ (List.Perm.refl _)] at he
  rw [RegularAverages.hol_gauge V u _ _ hc, he, show AdF1 u A ν = AdF0 u (A ν) from rfl,
    Dfw_gauge, AdF0, Ad_gauge]

/-- Gauge covariance for data specified on all bonds of a region, as in the local gauge
of Supplement `lem:regular-averages` (ii). The region must contain the `ν`-bonds starting
in the box of radius `5h + 1`, including their second ends. -/
theorem gradMean_gauge_of_eqOnBondsOf (a : ℂ) (u : Site Fine → GLN) {R : Set (Site Fine)}
    (hV : EqOnBondsOf R (V.gauge u) V') (hA : EqOnBondsOf R A' (AdF1 u A))
    (hR : ∀ x, dinf x (up h m k j y) ≤ 5 * h + 1 → x ∈ SequenceOperators.bondsOf R ν) :
    gradMean a V' A' κ ν y = Ad (u (up h m k j y)) (gradMean a V A κ ν y) := by
  refine gradMean_gauge a u (eqOnBondsIn_iff_eqOnBondsOf.mpr (hV.mono ?_)) ?_
  · exact fun x hx ↦ (hR x (mem_siteBox.mp hx)).1
  · exact fun x hx ↦ hA ν x (hR x (mem_siteBox.mp hx))

/-- Local unitarity on the staircase box suffices for the supremum bound of the mean
in Supplement `lem:regular-averages` (ii). -/
theorem norm_gradMean_le (a : ℂ) {K : ℝ}
    (hV : ∀ ρ x, x ∈ siteBox (up h m k j y) (5 * h) →
      x + unit _ ρ ∈ siteBox (up h m k j y) (5 * h) → IsU (V ρ x))
    (hK : ∀ s ∈ gradSamples h, ‖Dfw a V κ (A ν) (ofs (up h m k j y) (gradOffset ν κ s))‖ ≤ K) :
    ‖gradMean a V A κ ν y‖ ≤ K := by
  let S : Subgroup GLN :=
    { carrier := {g | IsU g}
      mul_mem' := IsU.mul
      one_mem' := IsU.one
      inv_mem' := IsU.inv }
  unfold gradMean
  refine norm_inv_smul_sum_le (by rw [card_gradSamples]; positivity) rfl fun s hs ↦ ?_
  have hu : IsU (V.hol (stair (up h m k j y) (gradOffset ν κ s) [0, 1, 2, 3] 0)) :=
    Config.hol_mem_subgroup (U := V) (K := S) (S := (· ∈ siteBox (up h m k j y) (5 * h)))
      hV fun _ hb ↦ gradSample_stair_mem _ hs hb
  rw [SupportCont.opNorm_Ad_unitary hu]
  exact hK s hs

end Local

variable {G : GaugeGroup N} {U : Config N (nn h m k j)} {V : Config N (nn h m k (j + 1))}
  {X : Finset (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω r : ℝ}

/-- Hölder estimate for the staircase mean of the fine gradient (Supplement
`lem:regular-averages` (ii), `eq:translated-transports`), with the same error constant
as for the averages in part (i). -/
theorem IsRegularAverage.holderBoundOn_gradMean (H : IsRegularAverage G U V X Y ω)
    [CompactSpace G.carrier] (hj : j < k) (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hω : Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ r) (a : ℂ) {A : Form1 N Fine}
    {c β M : ℝ} {s : ℕ} (hβ : β ≤ 1) (hs : 4 * s < Coarse)
    (hf : HolderBoundOn U Y Y ((2 * h + 1) * s) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ Dfw a U i.1 (A i.2)) c β)
    (hM : ∀ (i : Fin 4 × Fin 4) x, (∀ v ∈ plaqCell i.1 i.2, ofs x v ∈ Y) →
      ‖Dfw a U i.1 (A i.2) x‖ ≤ M) :
    HolderBoundOn V X X s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ gradMean a U A i.1 i.2) (c + averageConst N h * s * ω * M) β := by
  refine H.holderBoundOn_stairMean (ι := Fin 4 × Fin 4) hj hG hr hω
    (fun i ↦ zero_mem_plaqCell i.1 i.2) (fun _ _ hv σ ↦ mem_Icc_of_mem_plaqCell hv σ)
    hβ hs hf hM (T := gradSamples h) (card_pos.mp (by rw [card_gradSamples]; positivity))
    (fun i ↦ gradOffset i.2 i.1) (fun _ _ ↦ [0, 1, 2, 3])
    (fun i t y ↦ U.hol (stair (up h m k j y) (gradOffset i.2 i.1 t) [0, 1, 2, 3] 0))
    (fun _ _ _ ↦ List.Perm.refl _) (fun _ _ ht ↦ (gradOffset_bounds ht).1) ?_
  intro i t _ y _
  refine ⟨hol_isU H.isGField.gauge _, ?_⟩
  rw [sub_self, norm_zero]
  have := H.nonneg
  positivity

end CoreLean.MultiscaleAverages
