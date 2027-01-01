module

public import CoreLean.WilsonLoop.Core.GradientAverage
public import CoreLean.WilsonLoop.Core.GradientMean
import CoreLean.WilsonLoop.Core.StraightLiftPerturbation

/-!
# The gradient of the first average as a transported mean

## Main statements

* `norm_gradMean_sub_one_le` compares the staircase mean near the identity with its value at
  the trivial configuration.
* `exists_norm_Dfw_Qstep_sub_gradMean_le` bounds the error in replacing the difference of
  the first average by the transported mean of fine differences, at a single coarse bond.
* `exists_norm_Dfw_Qstep_le_of_plaqBoundHS` bounds the forward difference by `L` times
  the bound on the fine differences plus the error `C ω M`.

## Implementation notes

Both differences use spacing one, so the mean carries a factor of `L = 2h + 1`. We compare
both terms with their values at the trivial configuration in the same local gauge. Replacing
the transport along a staircase by the identity costs a multiple of the fine difference, which
at spacing one is at most twice the bound of the form. So the error is proportional to the
bound of the form, as in the source.

## References

* Supplement `lem:regular-averages` (ii), `eq:translated-transports`.
* Core `lem:axial-box`, `lem:covariance` (ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean.MultiscaleAverages

open Finset LatticePaths Blocks BlockPaths RelativeAverage WilsonLoop BlockHolonomies

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)
local notation "L" => (2 * h + 1 : ℕ)

/-- In the comparison of Supplement `lem:regular-averages` (ii), removing the staircase
transports costs at most `8 L a K` and removing the fine bond transport costs at most
`4 a M`. The configuration is read on the bonds starting within `5h` of the block centre and
need be unitary only on those in the staircase box. The form is read in the component `ν`
within `5h + 1`. -/
theorem norm_gradMean_sub_one_le [NeZero N] {W : Config N Fine} {B : Form1 N Fine}
    {μ ν : Fin 4} {y : Site Coarse} {a M K : ℝ} (ha : a ≤ 1 / 2)
    (hW : ∀ ρ z, dinf z (up h m k j y) ≤ 5 * h → ‖(W ρ z : Mat) - 1‖ ≤ a)
    (hB : ∀ z, dinf z (up h m k j y) ≤ 5 * h + 1 → ‖B ν z‖ ≤ M)
    (hU : ∀ ρ z, z ∈ siteBox (up h m k j y) (5 * h) →
      z + unit _ ρ ∈ siteBox (up h m k j y) (5 * h) → IsU (W ρ z))
    (hK : ∀ z, dinf z (up h m k j y) ≤ 5 * h → ‖Dfw 1 W μ (B ν) z‖ ≤ K) :
    ‖gradMean 1 W B μ ν y - gradMean 1 1 B μ ν y‖ ≤
      2 * ((4 * L : ℕ) * a) * K + 4 * a * M := by
  classical
  have ha₀ := (norm_nonneg _).trans (hW 0 (up h m k j y) (by simp))
  -- Extend the bonds of the staircase box by the identity for the global path estimate.
  let W₀ : Config N Fine := fun ρ z ↦ if z ∈ siteBox (up h m k j y) (5 * h) ∧
    z + unit _ ρ ∈ siteBox (up h m k j y) (5 * h) then W ρ z else 1
  have hu₀ : W₀.IsGaugeField := by
    intro ρ z
    dsimp only [W₀]
    split_ifs with hz
    · exact hU ρ z hz.1 hz.2
    · exact IsU.one
  have hw₀ (ρ z) : ‖(W₀ ρ z : Mat) - 1‖ ≤ a := by
    dsimp only [W₀]
    split_ifs with hz
    · exact hW ρ z (mem_siteBox.mp hz.1)
    · simpa using ha₀
  have he : EqOnBondsIn (siteBox (up h m k j y) (5 * h)) W W₀ := by
    rintro ⟨ρ, z⟩ hz
    obtain ⟨hz₀, hz₁⟩ := mem_bondsIn.mp hz
    exact (ite_eq_left ⟨hz₀, hz₁⟩).symm
  unfold gradMean
  rw [← smul_sub, ← sum_sub_distrib]
  refine norm_inv_smul_sum_le (by rw [card_gradSamples]; positivity) rfl fun s hs ↦ ?_
  let v := gradOffset (ν := ν) (κ := μ) s
  let z := ofs (up h m k j y) v
  let γ := stair (up h m k j y) v [0, 1, 2, 3] 0
  obtain ⟨hl, hd⟩ := gradOffset_bounds (ν := ν) (κ := μ) hs
  have hz : dinf z (up h m k j y) ≤ 5 * h := by
    refine GridMaps.dinf_ofs_self_le _ fun σ ↦ ?_
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hd σ
  have hlen : γ.length ≤ 4 * L := by
    rw [Fin.sum_univ_four] at hl
    simpa only [γ, v, length_stair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, add_assoc] using hl
  have hh := Config.hol_congr he (γ := γ) fun _ hb ↦ gradSample_stair_mem _ hs hb
  have ht := norm_Ad_hol_sub_le hu₀ (V' := 1) (fun _ _ ↦ IsU.one) hw₀ γ (Dfw 1 W μ (B ν) z)
  rw [← hh, Config.hol_one, Ad_one] at ht
  rw [Config.hol_one, Ad_one]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Dfw 1 W μ (B ν) z) _).trans
    (add_le_add (ht.trans ?_) (norm_Dfw_one_sub_le ha (hW μ z hz)
      (hB _ ((dinf_triangle _ z _).trans ?_))))
  · gcongr
    exact hK z hz
  · exact (Nat.add_le_add (dinf_add_unit z μ) hz).trans_eq (Nat.add_comm _ _)

/-- **The gradient of the first average at a coarse bond**, Supplement
`lem:regular-averages` (ii). At spacing one it is `L` times the staircase mean up to
`C ω M`, for plaquettes at most `ω` on the cube of half-width `6L` around the block centre. The
configuration `V` has values in `G` and the form is bounded by `M` on the bonds of that cube.
The coarse configuration `V'` need agree with the average of `V` only on the bond along which
we take the difference. -/
theorem exists_norm_Dfw_Qstep_sub_gradMean_le [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k →
      2 * (6 * ((2 * h + 1 : ℕ) : ℤ)) + 2 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} {A : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))}
        {ω M : ℝ},
      (∀ ρ z, z ∈ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) →
        z + unit _ ρ ∈ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) → V ρ z ∈ G.carrier ∧ ‖A ρ z‖ ≤ M) →
      0 ≤ ω → ω ≤ c → 0 ≤ M →
      PlaqBoundHS V (boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
        (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ))) ω →
      ∀ {V' : Config N (nn h m k (j + 1))} {μ ν : Fin 4}, V' μ y = avgM V (up h m k j y) μ h →
      ‖Dfw 1 V' μ (Qstep h m k j V A ν) y - ((2 * h + 1 : ℕ) : ℂ) • gradMean 1 V A μ ν y‖ ≤
        C * ω * M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hD⟩ := exists_norm_Dfw_Qstep_sub_le N h
  obtain ⟨K₀, hK₀, hcube⟩ := exists_isAverageGauge_cube G hG h
  obtain ⟨c, hc, hcube⟩ := hcube (lt_min hc₁ one_half_pos)
  let ℓ := 2 * h + 1
  refine ⟨c, (C₁ + ℓ * (4 * (4 * ℓ : ℕ) + 4)) * K₀, hc, by positivity, ?_⟩
  intro m k j hj hn V A y ω M hVA hω hωc hM hPl V' μ ν hV'
  obtain ⟨ha, u, W, B, hg⟩ := hcube hj hn hVA hω hωc hM hPl
  let W' : Config N (nn h m k (j + 1)) := fun ρ x ↦ avgM W (up h m k j x) ρ h
  -- The regional gauge acts by the same conjugation on both terms.
  have hbox (z) (hz : dinf z (up h m k j y) ≤ 5 * h + 2) :
      z ∈ boxR (up h m k j y) (fun _ ↦ -(6 * (ℓ : ℤ))) (fun _ ↦ 6 * (ℓ : ℤ)) :=
    mem_boxR_of_dinf_le (by omega)
  have hQ := hg.Dfw_Qstep_eq (ν := ν) (W' := W') hj hV' rfl
  have hGm := gradMean_gauge_of_eqOnBondsOf (y := y) (κ := μ) (ν := ν) (A := A)
    1 u hg.gauge_eq hg.form_eq fun z hz ↦
      ⟨hbox z (by omega), hbox _ ((dinf_triangle _ z _).trans
        ((Nat.add_le_add (dinf_add_unit z ν) hz).trans (by omega)))⟩
  rw [← SupportCont.opNorm_Ad_unitary (hg.unitary (up h m k j y)), Ad_sub, Ad_smul, ← hQ, ← hGm]
  -- Compare both terms with the same difference at the trivial configuration.
  have hnear := hD (by omega) (mul_nonneg hK₀ hω) (ha.trans (min_le_left _ _)) hM
    hg.norm_sub_one_le hg.norm_form_le (W' := W') (μ := μ) (ν := ν) (y := y) rfl
  have hWu (ρ z) (h₀ : z ∈ boxR (up h m k j y) (fun _ ↦ -(6 * (ℓ : ℤ))) (fun _ ↦ 6 * (ℓ : ℤ)))
      (h₁ : z + unit _ ρ ∈ boxR (up h m k j y) (fun _ ↦ -(6 * (ℓ : ℤ)))
        (fun _ ↦ 6 * (ℓ : ℤ))) : IsU (W ρ z) := by
    rw [← hg.gauge_eq ρ z ⟨h₀, h₁⟩, Config.gauge]
    exact (IsU.mul (hg.unitary _) (G.unitary _ (hVA ρ z h₀ h₁).1)).mul (IsU.inv (hg.unitary _))
  -- At spacing one a fine difference is at most twice the bound of the form.
  have hmean := norm_gradMean_sub_one_le (μ := μ) (ν := ν) (y := y) (K := 2 * M)
    (ha.trans (min_le_right _ _)) (fun ρ z _ ↦ hg.norm_sub_one_le ρ z)
    (fun z _ ↦ hg.norm_form_le ν z)
    (fun ρ z hz hz' ↦ hWu ρ z (hbox z ((mem_siteBox.mp hz).trans (by omega)))
      (hbox _ ((mem_siteBox.mp hz').trans (by omega)))) fun z hz ↦ by
      have hp := plaqIn_boxR_of_dinf_le hz μ ν
      have hd := norm_mul_norm_Dfw_le_of_norm_Ad_le (C := 1) one_ne_zero (fun Z ↦
        (SupportCont.opNorm_Ad_unitary (hWu μ z hp.1 hp.2.1) Z).trans_le (one_mul _).ge) (B ν)
      rw [norm_one, one_mul, one_mul] at hd
      linarith [hg.norm_form_le ν z, hg.norm_form_le ν (z + unit _ μ)]
  rw [Dfw_one_Qstep_one_eq_smul_gradMean hj] at hnear
  calc
    _ ≤ C₁ * (K₀ * ω) * M +
        ℓ * (2 * ((4 * ℓ : ℕ) * (K₀ * ω)) * (2 * M) + 4 * (K₀ * ω) * M) := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((ℓ : ℂ) • gradMean 1 1 B μ ν y) _).trans
        (add_le_add hnear ?_)
      rw [← smul_sub, norm_smul, Complex.norm_natCast, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hmean (by positivity)
    _ = _ := by ring

/-- **The forward difference of the average** (Supplement `lem:regular-averages`(ii), the second
bound, at a bond). There are numbers `c > 0` and `C`, which depend on `G` and `L = 2h + 1` only,
with the following property. Let `V` be a configuration of `T^{(j)}` with values in `G` on the
bonds of the cube `R` of half-width `6L` around the centre `Ly` of a block, whose plaquettes in `R`
are at most `ω ≤ c` (`|·|`), let `‖A‖ ≤ M` on the bonds of `R`, and let `‖(D_{V,μ}A_ν)(z)‖ ≤ K`
at the spacing `1` at the first corners `z` of the plaquettes `p_{μν}(z)` of `R`. If `V'` is the
average `M(V)` on the bond `(y, μ)`, then `‖(D_{V',μ}(Q(V)A)_ν)(y)‖ ≤ L K + C ω M` at the
spacing `1`. -/
theorem exists_norm_Dfw_Qstep_le_of_plaqBoundHS [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k →
      2 * (6 * ((2 * h + 1 : ℕ) : ℤ)) + 2 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} {A : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))}
        {ω M K : ℝ},
      (∀ ρ z, z ∈ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) →
        z + unit _ ρ ∈ boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) → V ρ z ∈ G.carrier ∧ ‖A ρ z‖ ≤ M) →
      0 ≤ ω → ω ≤ c → 0 ≤ M →
      PlaqBoundHS V (boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
        (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ))) ω →
      ∀ {V' : Config N (nn h m k (j + 1))} {μ ν : Fin 4}, V' μ y = avgM V (up h m k j y) μ h →
      (∀ z, PlaqIn (boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ))) μ ν z → ‖Dfw 1 V μ (A ν) z‖ ≤ K) →
      ‖Dfw 1 V' μ (Qstep h m k j V A ν) y‖ ≤ (2 * h + 1 : ℕ) * K + C * ω * M := by
  obtain ⟨c, C, hc, hC, hE⟩ := exists_norm_Dfw_Qstep_sub_gradMean_le G hG h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn V A y ω M K hVA hω hωc hM hPl V' μ ν hV' hK
  have herr := hE hj hn hVA hω hωc hM hPl (ν := ν) hV'
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add ?_ herr)
  rw [norm_smul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left (norm_gradMean_le 1 ?_ ?_) (by positivity)
  · intro ρ z hz _
    have hp := plaqIn_boxR_of_dinf_le (mem_siteBox.mp hz) ρ ν
    exact G.unitary _ (hVA ρ z hp.1 hp.2.1).1
  · intro s hs
    refine hK _ (plaqIn_boxR_of_dinf_le (GridMaps.dinf_ofs_self_le _ ?_) μ ν)
    intro σ
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (gradOffset_bounds (ν := ν) (κ := μ) hs).2 σ

end CoreLean.MultiscaleAverages
