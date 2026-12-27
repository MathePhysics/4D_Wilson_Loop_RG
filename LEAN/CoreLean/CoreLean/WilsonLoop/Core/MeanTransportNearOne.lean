module

public import CoreLean.ContourGauge
public import CoreLean.RelativeAverageGc
public import CoreLean.RelativeAverageLocal
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.BlockMeanTransports
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm

/-!
# The mean transports of a complex configuration near `1`

A configuration with values in `Gᶜ` near `1` on the bonds of a block has mean transports near `1` in
`Gᶜ` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:moved-transports`(ii) at the trivial
configuration; used for `eq:box-first-transports` in the proof of `lem:boundary-field-second`).
Upstream's `RelativeAverage.trans_moveC_mem_Gc` has the group for a move `e^{iB}U` with a form `B`
on the whole lattice.

## Main statements

* `CoreLean.Config.hol_mem_subgroup`: the transports along a path lie in the group of the values.
* `CoreLean.RelativeAverage.exists_trans_near_one`: the transports lie in `Gᶜ`, and within
  `2048 (h + 1) δ` of `1` if the configuration is within `δ` of `1`.

## References

* Core `def:group-mean`, `lem:moved-transports`(ii), `lem:group-mean`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open LatticePaths BlockPaths MeanTransports AxialReference AxialStraightLattice Transports
  WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The transport of a configuration along a path in `S` lies in every subgroup which contains the
values of the configuration at the bonds of `S`. -/
theorem Config.hol_mem_subgroup {n : ℕ} [NeZero n] {K : Subgroup GLN} {U : Config N n}
    {S : Site n → Prop} (hU : ∀ σ w, S w → S (w + unit n σ) → U σ w ∈ K) {γ : List (Bond n)}
    (hγ : ∀ b ∈ γ, S b.site ∧ S b.plus) : U.hol γ ∈ K := by
  refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
  obtain ⟨⟨w, σ, p⟩, hb, rfl⟩ := List.mem_map.1 hg
  obtain ⟨h₁, h₂⟩ := hγ _ hb
  cases p
  · exact K.inv_mem (hU _ _ h₂ (by simpa [Bond.plus] using h₁))
  · exact hU _ _ h₁ h₂

namespace RelativeAverage

/-- **The transports of a configuration near `1` are near `1`** (Core `lem:moved-transports`(ii) at
the trivial configuration): there is `c > 0`, depending on `G` only, such that for a configuration
with values in `Gᶜ` within `δ` of `1` on the bonds of the block of half-width `h` about `y`,
`(h + 1) δ ≤ c`, the mean transports from `y` lie in `Gᶜ`, within `2048 (h + 1) δ` of `1`. -/
theorem exists_trans_near_one (G : GaugeGroup N) [CompactSpace G.carrier] :
    ∃ c > (0 : ℝ), ∀ {n : ℕ} [NeZero n] {h : ℕ} {V : Config N n} {y : Site n} {δ : ℝ},
      4 * h + 2 ≤ n → (h + 1) * δ ≤ c →
      (∀ μ z, Bm y h z → Bm y h (z + unit n μ) →
        V μ z ∈ G.complexified ∧ ‖(V μ z : Mat) - 1‖ ≤ δ) →
      0 ≤ δ → ∀ x : Pts h, trans V y h x ∈ G.complexified ∧
        ‖(trans V y h x : Mat) - 1‖ ≤ 2048 * (h + 1) * δ := by
  obtain ⟨r, hr, hlog⟩ := Metric.eventually_nhds_iff_ball.1
    (G.eventually_logM_mem_lieC_of_mem_complexified)
  refine ⟨min (r / 128) (1 / 65536), by positivity, ?_⟩
  intro n _ h V y δ hn hδc hV hδ x
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  set t := (h + 1) * δ
  have ht : 0 ≤ t := by positivity
  have hδt : δ ≤ t := le_mul_of_one_le_left hδ (by linarith)
  have ht₁ : t ≤ 1 / 65536 := hδc.trans (min_le_right _ _)
  have ht₂ : t * 128 ≤ r := (le_div_iff₀ (by norm_num)).1 (hδc.trans (min_le_left _ _))
  have hδ₁ : δ ≤ 1 / 2 := by linarith
  -- the paths of the block
  have hpath (Γ : Ords (offP h x)) (b : Bond n) (hb : b ∈ stair y (offP h x) (ordG h x Γ) 0) :
      Bm y h b.site ∧ Bm y h b.plus :=
    stair_in_block hn (offP_inM h x) _ ((ordG_perm h x Γ).nodup_iff.2 (by decide)) b hb
  have hhol (Γ : Ords (offP h x)) : holG V y h x Γ ∈ G.complexified ∧
      ‖(holG V y h x Γ : Mat) - 1‖ ≤ 16 * t := by
    refine ⟨Config.hol_mem_subgroup (S := Bm y h) (fun σ w hw hw' ↦ (hV σ w hw hw').1) (hpath Γ),
      ?_⟩
    · refine (Config.norm_hol_sub_one_le_exp (S := Bm y h) (a := 2 * δ)
        (fun σ w hw hw' ↦ ?_) (hpath Γ)).trans ?_
      · have h₁ := (hV σ w hw hw').2
        have h₂ := Real.add_one_le_exp (2 * δ)
        exact ⟨by linarith, (Units.norm_inv_sub_one_le_two_mul _ h₁ hδ₁).trans (by linarith)⟩
      · have h₁ : ((stair y (offP h x) (ordG h x Γ) 0).length : ℝ) ≤ 4 * h := by
          exact_mod_cast length_stairG h y x Γ
        have h₂ : ((stair y (offP h x) (ordG h x Γ) 0).length : ℝ) * (2 * δ) ≤ 8 * t := by
          calc _ ≤ 4 * h * (2 * δ) := by gcongr
            _ ≤ 8 * t := by unfold t; nlinarith
        have h₃ := Real.exp_bound_div_one_sub_of_interval (x := 8 * t) (by positivity) (by linarith)
        have h₄ : 1 / (1 - 8 * t) ≤ 1 + 16 * t := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        linarith [Real.exp_le_exp.2 h₂]
  -- the exponents of the quotients
  have hexp (i : Fin (nG h x)) : expsG V y h x i ∈ G.lieC ∧ ‖expsG V y h x i‖ ≤ 128 * t := by
    obtain ⟨h₁, h₂⟩ := hhol (enumG h x i)
    obtain ⟨h₃, h₄⟩ := hhol (firstG h x)
    have h₅ := Units.norm_inv_sub_one_le_two_mul _ h₄ (by linarith)
    have hq : ‖((holG V y h x (enumG h x i) * (holG V y h x (firstG h x))⁻¹ : GLN) : Mat) - 1‖ ≤
        64 * t := by
      have h₆ := one_add_norm_mul_sub_one (holG V y h x (enumG h x i) : Mat)
        ((holG V y h x (firstG h x))⁻¹ : GLN)
      rw [Units.val_mul]
      nlinarith [norm_nonneg ((holG V y h x (enumG h x i) : Mat) - 1),
        norm_nonneg ((((holG V y h x (firstG h x))⁻¹ : GLN) : Mat) - 1)]
    refine ⟨(G.lieCSubmodule G.lieInput_of_compactSpace).smul_mem _ (hlog _
      (mem_ball_iff_norm.2 (hq.trans_lt ?_)) _
        (G.complexified.mul_mem h₁ (G.complexified.inv_mem h₃)) rfl), ?_⟩
    · rcases ht.eq_or_lt with h | h
      · rw [← h, mul_zero]; exact hr
      · linarith
    · unfold expsG
      rw [norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
      exact (RegularAverages.norm_LogM_le (hq.trans (by linarith))).trans (by linarith)
  have h512 : ∀ i, ‖expsG V y h x i‖ ≤ 1 / 512 := fun i ↦ (hexp i).2.trans (by linarith)
  obtain ⟨Z, hZ, hZn, hZs⟩ := GroupMean.group_mean_lieC G G.lieInput_of_compactSpace
    (card_ords_pos _) (expsG V y h x) (1 / 512) h512 (by norm_num) fun i ↦ (hexp i).1
  have hZm : Z = meanV (expsG V y h x) :=
    meanV_unique (card_ords_pos _) h512 (by linarith) hZs
  have hZ' : ‖Z‖ ≤ 2 * (128 * t) :=
    hZm ▸ norm_meanV_le (card_ords_pos _) h512 _ fun i ↦ (hexp i).2
  obtain ⟨h₁, h₂⟩ := hhol (firstG h x)
  unfold trans mean
  rw [← hZm]
  refine ⟨G.complexified.mul_mem (Subgroup.subset_closure ⟨Z, hZ, rfl⟩) h₁, ?_⟩
  have h₃ := norm_expU_I_smul_sub_one_le_two_mul (hZ'.trans (by linarith))
  have h₄ := one_add_norm_mul_sub_one (expU (Complex.I • Z) : Mat) (holG V y h x (firstG h x))
  rw [Units.val_mul, mul_assoc]
  have h₅ := norm_nonneg ((expU (Complex.I • Z) : Mat) - 1)
  have h₆ := norm_nonneg ((holG V y h x (firstG h x) : Mat) - 1)
  change _ ≤ 2048 * t
  nlinarith

end RelativeAverage

end CoreLean
