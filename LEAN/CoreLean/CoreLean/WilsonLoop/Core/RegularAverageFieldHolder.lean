module

public import CoreLean.WilsonLoop.Core.GradientMean
public import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.FamilyNearBounds
import CoreLean.WilsonLoop.Core.FormDefectCurlLocality
import CoreLean.WilsonLoop.Core.GradientMeanAverage
import CoreLean.WilsonLoop.Core.RegularAverageRemainder

/-!
# The averages of a regular gauge field: the Hölder number of the gradient

The gradient of `Q₁Z = Q(U)Z` with the transports of `M(U)` has on `X` at most the Hölder number of
the gradient of `Z` on `X⁺`, up to `C α_r (a₀/a_j)^{1-β}` times the lower numbers of `Z`.

## Main statements

* `MultiscaleAverages.exists_holderBoundOn_Dfw_Qstep`: the bound for a regular average on finite
  sets of sites.
* `IsRegularAverageSetting.exists_holderGradOn_firstQ_le`: the third bound of Supplement
  `lem:regular-averages` (ii) for the norms on sets of the continuum torus.

## Implementation notes

The gradient of the average is the transported mean `gradMean` of the fine gradient plus an error.
The mean keeps the Hölder number by `eq:translated-transports`. The error is at most `C ω M` at
spacing one, and since distinct sites are at least one step apart this supremum bound is a Hölder
bound with the further factor `2 s^β`, where `s = a_j/a₀`. In the units of the source this factor
turns `a₀/a_j` into `(a₀/a_j)^{1-β}`.

## References

* Supplement `lem:regular-averages` (ii), `eq:translated-transports`, `def:regular-families`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop BlockHolonomies PairTerms

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Finite sets of sites -/

/-- **The Hölder bound of the gradient of the first average** (Supplement
`lem:regular-averages` (ii), the third bound) for a regular average on finite sets of sites. There
are `c > 0` and `C`, depending on `G` and `L = 2h + 1` only, such that for plaquettes at most
`ω ≤ c` a Hölder bound `c₀` of the fine gradient on `Y` at the scale `L s` gives for the gradient
of `Q(U)A` with the transports of the average on `X`, at the scale `s`, the bound `c₀` plus two
errors: `C₀ s ω K` of the transports, with `C₀ = averageConst N h`, and `2 C ω M s^β/(L|a|)` of the
average. Here `M` bounds the form and `K` its gradient on `Y`. -/
theorem MultiscaleAverages.exists_holderBoundOn_Dfw_Qstep [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k →
      2 * (6 * ((2 * h + 1 : ℕ) : ℤ)) + 2 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} {V : Config N (nn h m k (j + 1))}
        {X : Finset (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω r : ℝ},
      IsRegularAverage G U V X Y ω → G.IsLogRadius r →
      Real.sqrt N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ r → ω ≤ c →
      ∀ {a : ℂ}, a ≠ 0 → ∀ {A : Form1 N (nn h m k j)} {c₀ β M K : ℝ} {s : ℕ},
      0 ≤ β → β ≤ 1 → 4 * s < nn h m k (j + 1) → 0 ≤ M →
      HolderBoundOn U Y Y ((2 * h + 1) * s) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ Dfw a U i.1 (A i.2)) c₀ β →
      (∀ b ∈ bondsIn Y, ‖A b.1 b.2‖ ≤ M) →
      (∀ (i : Fin 4 × Fin 4) x, (∀ v ∈ plaqCell i.1 i.2, ofs x v ∈ Y) →
        ‖Dfw a U i.1 (A i.2) x‖ ≤ K) →
      HolderBoundOn V X X s (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
        (fun i ↦ Dfw (((2 * h + 1 : ℕ) : ℂ) * a) V i.1 (Qstep h m k j U A i.2))
        (c₀ + averageConst N h * s * ω * K +
          2 * (C * ω * M / ((2 * h + 1 : ℕ) * ‖a‖)) * (s : ℝ) ^ β) β := by
  obtain ⟨c, C, hc, hC, hE⟩ := exists_norm_Dfw_Qstep_sub_gradMean_le G G.isClosed_mats h
  have hG := GaugeGroup.lieInput_of_isClosed G.isClosed_mats
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn U V X Y ω r H hr hωr hωc a ha A c₀ β M K s hβ₀ hβ hs hM hf hA hK
  have hω := H.nonneg
  have hmean := H.holderBoundOn_gradMean hj hG hr hωr a hβ hs hf hK
  -- the error of the mean at the bonds of `X`
  have herr (i : Fin 4 × Fin 4) (y) (hy : ∀ v ∈ plaqCell i.1 i.2, ofs y v ∈ X) :
      ‖Dfw (((2 * h + 1 : ℕ) : ℂ) * a) V i.1 (Qstep h m k j U A i.2) y -
        gradMean a U A i.1 i.2 y‖ ≤ C * ω * M / ((2 * h + 1 : ℕ) * ‖a‖) := by
    have hp := plaqIn_coe_iff.2 (plaqCorners_subset_of_forall_plaqCell hy)
    have hcube : boxR (up h m k j y) (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ)))
        (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ)) ⊆ (Y : Set _) := by
      rintro _ ⟨v, hv, rfl⟩
      exact H.ofs_mem hp.1 fun σ ↦ by have := hv σ; dsimp only at this; omega
    rw [norm_Dfw_sub_gradMean_eq ha]
    gcongr
    exact hE hj hn (fun ρ z hz hz' ↦ ⟨H.isGField ρ z,
      hA (ρ, z) (mem_bondsIn.2 ⟨hcube hz, hcube hz'⟩)⟩) hω hωc hM
      (H.plaq_le.mono hcube le_rfl) (H.avg_eq i.1 y hp.1 hp.2.1)
  have hU : ∀ b ∈ bondsIn X, IsU (V b.1 b.2) := fun b hb ↦
    (H.norm_apply_sub_hol_seg_le hG hr hωr (mem_bondsIn.1 hb).1 (mem_bondsIn.1 hb).2).1
  refine (hmean.add (HolderBoundOn.of_norm_le_on_cells hU hs
    (fun i : Fin 4 × Fin 4 ↦ zero_mem_plaqCell i.1 i.2) (by positivity) hβ₀ herr)).congr_fun ?_
  intro i y _
  exact (add_sub_cancel _ _).symm

/-! ### Sets of the continuum torus -/

namespace WilsonLoop.IsRegularAverageSetting

variable {A : SeqDom} {s : A.IsLocalShift} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}
  {U U' : Config N (SequenceAverages.N0 s.fine)} {αr β : ℝ}

/-- The gradient of a form at a site whose cell lies in the collar reads the gauge field on the
bonds of the collar (Supplement `lem:regular-averages` (ii)). -/
private theorem Dfw_eq_of_plaqCell_subset (hU : EqOnBondsIn (plusCollar s X) U U')
    (Z : Form1 N (SequenceAverages.N0 s.fine)) (i : Fin 4 × Fin 4)
    (x : Site (SequenceAverages.N0 s.fine))
    (hx : ∀ v ∈ plaqCell i.1 i.2, ofs x v ∈ plusCollar s X) :
    Dfw (aC s.fine) U' i.1 (Z i.2) x = Dfw (aC s.fine) U i.1 (Z i.2) x := by
  have hp := plaqIn_coe_iff.2 (plaqCorners_subset_of_forall_plaqCell hx)
  exact Transports.gradU_congr (hU (i.1, x) (mem_bondsIn.2 ⟨hp.1, hp.2.1⟩)).symm rfl rfl _

/-- The Hölder number of the gradient of `Z` on `X⁺` is a Hölder bound on the collar, for a gauge
field which agrees with `U` on the bonds of the collar (Supplement `lem:regular-averages` (ii)). -/
theorem holderBoundOn_Dfw_plusCollar (h : IsRegularAverageSetting G s j X U αr)
    (hU : EqOnBondsIn (plusCollar s X) U U') (Z : Form1 N (SequenceAverages.N0 s.fine)) :
    HolderBoundOn U' (plusCollar s X) (plusCollar s X) ((2 * hS A + 1) * A.L ^ j)
      (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2) (fun i ↦ Dfw (aC s.fine) U' i.1 (Z i.2))
      (holderGradOn s.fine (plusDomain A X) (j + 1) U β Z) β := by
  have hf := ((holderBoundOn_Dfw_of_holderGradOn_le (β := β) (h := rfl) (S' := s.fine)
    (X := plusCollar s X) (V := U) (A := Z) holderNormOn_nonneg
    (fun μ ν x x' ↦ pairBox_subset_of_plusCollar _ (squareOffsets_nonempty μ ν) x x')
    le_rfl).congr hU h.four_mul_pow_succ_lt
      fun i : Fin 4 × Fin 4 ↦ zero_mem_plaqCell i.1 i.2).congr_fun (Dfw_eq_of_plaqCell_subset hU Z)
  rw [← L_eq A, ← pow_succ']
  exact hf

/-- The supremum of the gradient of `Z` on `X⁺` bounds the gradient on the collar, for a gauge
field which agrees with `U` on the bonds of the collar (Supplement `lem:regular-averages` (ii)). -/
theorem norm_Dfw_le_supGradOn_of_plusCollar (hU : EqOnBondsIn (plusCollar s X) U U')
    (Z : Form1 N (SequenceAverages.N0 s.fine)) (i : Fin 4 × Fin 4)
    (x : Site (SequenceAverages.N0 s.fine))
    (hx : ∀ v ∈ plaqCell i.1 i.2, ofs x v ∈ plusCollar s X) :
    ‖Dfw (aC s.fine) U' i.1 (Z i.2) x‖ ≤ supGradOn s.fine (plusDomain A X) U Z := by
  rw [Dfw_eq_of_plaqCell_subset hU Z i x hx]
  exact le_supOn (a := (i.1, i.2, x))
    (f := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 s.fine) ↦
      ‖Transports.gradU (aC s.fine) U Z (q.1, q.2.1) q.2.2‖)
    (plaqIn_mono s.fine plusCollar_subset
      (plaqIn_coe_iff.2 (plaqCorners_subset_of_forall_plaqCell hx)))

/-- A Hölder bound on the sites of `X` of the gradient of `Q(U')Z`, for a gauge field `U'` which
agrees with `U` on the bonds of the collar, bounds the Hölder number of the gradient of `Q₁Z` with
the transports of `M(U)` (Supplement `lem:regular-averages` (ii)). -/
theorem holderGradOn_firstQ_le_of_holderBoundOn (hU : EqOnBondsIn (plusCollar s X) U U')
    {Z : Form1 N (SequenceAverages.N0 s.fine)} {c : ℝ} (hc : 0 ≤ c)
    (hg : HolderBoundOn (Mcfg (hS A) A.mT (A.k + 1) (fun _ ↦ True)
        (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 0 U) (coarseSites A X) (coarseSites A X)
      (A.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ Dfw (aC A) (Mcfg (hS A) A.mT (A.k + 1) (fun _ ↦ True)
        (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 0 U) i.1
        (Qstep (hS A) A.mT (A.k + 1) 0 U' Z i.2)) c β) :
    holderGradOn A X j (s.twoRunAverage U) β (firstQ U Z) ≤ c := by
  have hn := four_mul_hS_add_two_le_nn s.fine A.k.succ_pos
  refine holderGradOn_cast_le (h := nn_succ_succ (hS A) A.mT A.k 0)
    (A := Qstep (hS A) A.mT (A.k + 1) 0 U Z) fineSet_eq_image_cast_coarseSites hc
    (hg.congr_fun fun i y hy ↦ ?_)
  have hp := plaqIn_coe_iff.2 (plaqCorners_subset_of_forall_plaqCell hy)
  exact Transports.gradU_congr rfl
    (Qstep_congr_of_collar hn hU (fun _ ↦ mem_plusCollar_of_dinf_up_le hp.1) Z i.2)
    (Qstep_congr_of_collar hn hU (fun _ ↦ mem_plusCollar_of_dinf_up_le hp.2.1) Z i.2) _

/-- **The errors of the Hölder number in the units of Supplement `lem:regular-averages` (ii)**: for
`s = a_j/a₀`, `ω = α_r (a_{-1}/a_j)²` and `0 ≤ β` the error `C₀ s ω K` of the transports and the
error `2 (C₁ ω M/a₀) s^β` of the average are, times `a_j²`, at most
`(C₀ + 2C₁) α_r (a₀/a_j)^{1-β}(a_j M + a_j² K)`. -/
private theorem holder_error_le (hα : 0 ≤ αr) (hβ : 0 ≤ β) {C₀ C₁ H K M : ℝ} (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    sp A.L A.k j ^ 2 * (H + C₀ * (A.L ^ j : ℕ) * (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2) * K +
        2 * (C₁ * (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2) * M / a0 A) * ((A.L ^ j : ℕ) : ℝ) ^ β) ≤
      sp A.L A.k j ^ 2 * H + (C₀ + 2 * C₁) * αr * (a0 A / sp A.L A.k j) ^ (1 - β) *
        (sp A.L A.k j * M + sp A.L A.k j ^ 2 * K) := by
  have hKerr := average_error_le (A := A) (j := j) hα hC₀ hK
  have hMerr := average_error_le (A := A) (j := j) hα (mul_nonneg zero_le_two hC₁) hM
  have ha := a0_pos (S := A)
  have ht : 0 < sp A.L A.k j := Lattices.sp_pos A.Lpos j
  have hq : (1 : ℝ) ≤ ((A.L ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ A.Lpos
  have htq : sp A.L A.k j = ((A.L ^ j : ℕ) : ℝ) * a0 A := by
    rw [Nat.cast_pow]
    rfl
  set ω := αr / ((A.L : ℝ) ^ (j + 1)) ^ 2
  set t := sp A.L A.k j
  set q : ℝ := ((A.L ^ j : ℕ) : ℝ)
  -- the factor `s^β` turns `a₀/a_j` into `(a₀/a_j)^{1-β}`, which is the larger number
  have hpow : a0 A / t * q ^ β = (a0 A / t) ^ (1 - β) := by
    simpa only [q, Nat.cast_pow] using A.a0_div_sp_mul_rpow j β
  have hle : a0 A / t ≤ (a0 A / t) ^ (1 - β) := by
    rw [← hpow]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hq hβ)
  have hx₀ : 0 ≤ (a0 A / t) ^ (1 - β) := by positivity
  calc _ = t ^ 2 * H + t ^ 2 * (C₀ * q * ω * K) + 2 * C₁ * q * ω * M * (q ^ β * t) := by
        rw [htq]
        field_simp
    _ ≤ t ^ 2 * H + t ^ 2 * (C₀ * αr * (a0 A / t) * K) +
          2 * C₁ * αr * (a0 A / t) * M * (q ^ β * t) := by gcongr
    _ = t ^ 2 * H + t ^ 2 * (C₀ * αr * (a0 A / t) * K) +
          2 * C₁ * αr * (a0 A / t) ^ (1 - β) * (t * M) := by rw [← hpow]; ring
    _ ≤ t ^ 2 * H + t ^ 2 * (C₀ * αr * (a0 A / t) ^ (1 - β) * K) +
          2 * C₁ * αr * (a0 A / t) ^ (1 - β) * (t * M) := by gcongr
    _ ≤ _ := by
        have h₁ : 0 ≤ C₀ * αr * (a0 A / t) ^ (1 - β) * (t * M) := by positivity
        have h₂ : 0 ≤ 2 * C₁ * αr * (a0 A / t) ^ (1 - β) * (t ^ 2 * K) := by positivity
        linarith

/-- **Supplement `lem:regular-averages` (ii), the third bound**: there are `C` and `c > 0`, which
depend on `L` and `G` only, such that for `α_r ≤ c` the Hölder number of the gradient of `Q₁Z` with
the transports of `M(U)` on `X` is at most that of `Z` on `X⁺` plus `C α_r (a₀/a_j)^{1-β}` times the
two lower numbers, all scaled as in the source. The constants do not depend on `β`. -/
theorem exists_holderGradOn_firstQ_le [NeZero N] [CompactSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
    ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (SequenceAverages.N0 s.fine)}
      {αr : ℝ}, IsRegularAverageSetting G s j X U αr → αr ≤ c →
    ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 → ∀ (Z : Form1 N (SequenceAverages.N0 s.fine)),
      sp A.L A.k j ^ 2 * holderGradOn A X j (s.twoRunAverage U) β (firstQ U Z) ≤
        sp A.L A.k j ^ 2 * holderGradOn s.fine (plusDomain A X) (j + 1) U β Z +
          C * αr * (a0 A / sp A.L A.k j) ^ (1 - β) *
            (sp A.L A.k j * sup1On s.fine (plusDomain A X) Z +
              sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hmain⟩ :=
    MultiscaleAverages.exists_holderBoundOn_Dfw_Qstep G ((L - 1) / 2)
  obtain ⟨c₂, hc₂, -, r, hr, hsmall⟩ := IsLocalShift.exists_curvature_bound G G.isClosed_mats
  have hC₀ := averageConst_nonneg N ((L - 1) / 2)
  refine ⟨averageConst N ((L - 1) / 2) + 2 * C₁, min c₁ c₂, by positivity, lt_min hc₁ hc₂, ?_⟩
  rintro A s rfl j X U αr hset hαc β hβ Z
  rw [show (A.L - 1) / 2 = hS A from rfl] at hmain hC₀ ⊢
  have hM : 0 ≤ sup1On s.fine (plusDomain A X) Z := supOn_nonneg fun _ ↦ norm_nonneg _
  have hK : 0 ≤ supGradOn s.fine (plusDomain A X) U Z := supOn_nonneg fun _ ↦ norm_nonneg _
  have hH : 0 ≤ holderGradOn s.fine (plusDomain A X) (j + 1) U β Z := holderNormOn_nonneg
  have hα := hset.nonneg
  have hL : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
  have hωα : αr / ((A.L : ℝ) ^ (j + 1)) ^ 2 ≤ αr :=
    div_le_self hα (one_le_pow₀ (one_le_pow₀ hL))
  have hωr : Real.sqrt N * (4 * (2 * hS A + 1 : ℕ) ^ 2 * (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2)) ≤ r := by
    rw [← L_eq A]
    exact (hsmall αr hα (hαc.trans (min_le_right _ _)) A.L j A.Lpos).trans hr.meanRadiusOf_le
  have hA₂ : 2 ≤ A.mT + A.k := by
    have := A.one_le_mT
    have := hset.one_le
    have := hset.le_k
    omega
  obtain ⟨U', hU, hreg⟩ := hset.exists_isRegularAverage
  have hg := hmain (m := A.mT) (k := A.k + 1) (j := 0) A.k.succ_pos (s.two_mul_add_two_le_N0 hA₂)
    hreg hr hωr (hωα.trans (hαc.trans (min_le_left _ _))) (aC_ne_zero (S := s.fine)) hβ.1.le hβ.2.le
    (IsLocalShift.four_mul_pow_lt_coarse hset.le_k) hM (hset.holderBoundOn_Dfw_plusCollar hU Z)
    (fun b hb ↦ norm_le_sup1On s.fine Z ⟨plusCollar_subset (mem_bondsIn.1 hb).1,
      plusCollar_subset (mem_bondsIn.1 hb).2⟩) (norm_Dfw_le_supGradOn_of_plusCollar hU Z)
  -- the spacing of run A
  have haC : ((2 * hS A + 1 : ℕ) : ℂ) * aC s.fine = aC A := by
    rw [← L_eq A, aC, aC, ← s.L_mul_a0_fine]
    push_cast
    rfl
  have hnorm : ((2 * hS A + 1 : ℕ) : ℝ) * ‖aC s.fine‖ = a0 A := by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos (S := s.fine)).le, ← L_eq A,
      s.L_mul_a0_fine]
  rw [haC, hnorm] at hg
  have ha := a0_pos (S := A)
  exact (mul_le_mul_of_nonneg_left (holderGradOn_firstQ_le_of_holderBoundOn hU (by positivity) hg)
    (sq_nonneg _)).trans (holder_error_le hα hβ.1.le hC₀ hC₁ hK hM)

end WilsonLoop.IsRegularAverageSetting

end CoreLean
