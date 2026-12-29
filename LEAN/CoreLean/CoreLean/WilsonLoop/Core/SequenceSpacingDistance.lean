module

public import CoreLean.WalkDistance
public import CoreLean.WilsonLoop.Core.DeterminingSet
public import CoreLean.WilsonLoop.Core.LocalisedSetting
public import CoreLean.WilsonLoop.Core.ScaleTorusDistance
public import CoreLean.WilsonLoop.Core.SequenceSiteDistance
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The spacings of a sequence of domains and its weighted distance

The spacing `a(x)` of the layer of a site (`DomainSeq.spacingAt`) changes slowly in the weighted
distance `d(x, z)` of the sequence (`DomainSeq.siteDist`): crossing a layer costs at least the
separation times the block size, `ϱ = R L^e` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:distance`(ii)).  This file has the consequences for one sequence of domains, for a rate `ε`
with `log L ≤ ε ϱ`, on which `lem:collar-geometry` rests; the lemma itself, for a localised
sequence, is in `Core/SpacingsWeightedDistance.lean`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.siteDist_le_of_Ω_subset`: the weighted distance of a sequence is at
  most that of a sequence with smaller domains.
* `DomainSeq.abs_sc_sub_sc_le`: `|j(x) - j(z)| ≤ 1 + d(x, z) / ϱ`.
* `DomainSeq.spacingAt_le_mul_exp`: `a(z) ≤ L e^{ε d(x, z)} a(x)`.
* `DomainSeq.spacing_zero_mul_d1_le`: `|x - z|₁ ≤ L a(x) d(x, z) e^{ε d(x, z)}`.
* `DomainSeq.sum_exp_siteDist_le`: `lem:summation` over the determining set of the sequence.

## References

* Core, `def:distance`, `lem:distance`, `lem:summation`, `lem:collar-geometry`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Lattices

namespace DomainSeq

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R]
  [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

/-- The weighted distance of two fine sites is that of their points of the torus. -/
theorem siteDist_eq_toReal_wdist (x z : Site S.size) :
    D.siteDist x z = (wdist D.toSeqDom.toContSeq.D (S.emb x) (S.emb z)).toReal := by
  rw [siteDist, SeqDom.dF, D.ef_eq_emb, D.ef_eq_emb, Site.cast_symm_cast, Site.cast_symm_cast]

/-- **The weighted distance decreases in the domains** (Core, the proof of
`lem:collar-geometry`(i)): if the domains of `D'` lie in those of `D`, the weight `a_{j'(w)}⁻¹` of
`D'` at a point is at least the weight `a_{j(w)}⁻¹` of `D`, so that `d(x, z) ≤ d'(x, z)`.  The block
sizes and the separations of the two sequences play no role. -/
theorem siteDist_le_of_Ω_subset (h : ∀ i, D'.Ω i ⊆ D.Ω i) (x z : Site S.size) :
    D.siteDist x z ≤ D'.siteDist x z := by
  rw [siteDist_eq_toReal_wdist, siteDist_eq_toReal_wdist]
  refine ENNReal.toReal_mono (wdist_ne_top _ _ _) (WalkLocal.wdist_mono
    D.toSeqDom.toContSeq.D D'.toSeqDom.toContSeq.D rfl
    (WalkLocal.scale_mono D.toSeqDom.toContSeq.D D'.toSeqDom.toContSeq.D rfl
      fun j w hw ↦ ?_) _ _)
  have hw' : w ∈ D'.toSeqDom.Ω j := by rw [← D'.toSeqDom.toContSeq_Ω]; exact hw
  have := Scales.toTorus_mono (h j) hw'
  change w ∈ D.toSeqDom.toContSeq.Ω j
  rw [D.toSeqDom.toContSeq_Ω]
  exact this

/-- `ϱ = R L^e > 0`. -/
theorem sep_pos : 0 < (R : ℝ) * (S.L : ℝ) ^ e := by
  have h₁ : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  have h₂ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  positivity

/-- **`|j(x) - j(z)| ≤ 1 + d(x, z) / (R L^e)`** (Core, `lem:distance`(ii); upstream's
`SeqDom.sc_sub_le_dF`). -/
theorem abs_sc_sub_sc_le (x z : Site S.size) :
    |(D.toDomSeq.sc x : ℝ) - D.toDomSeq.sc z| ≤ 1 + D.siteDist x z / (R * (S.L : ℝ) ^ e) := by
  have h := D.toSeqDom.sc_sub_le_dF (x.cast D.size_eq_N0) (z.cast D.size_eq_N0)
  rw [D.sc_toSeqDom_cast, D.sc_toSeqDom_cast] at h
  push_cast at h
  exact h

variable {ε : ℝ}

/-- `t / ϱ` layers change the spacing by a factor of at most `e^{ε t}`, in logarithms:
`log L · t / ϱ ≤ ε t`, `ϱ = R L^e`, if `log L ≤ ε ϱ`. -/
theorem log_mul_div_sep_le (hε : Real.log S.L ≤ ε * (R * (S.L : ℝ) ^ e)) {t : ℝ} (ht : 0 ≤ t) :
    Real.log S.L * (t / (R * (S.L : ℝ) ^ e)) ≤ ε * t := by
  have hϱ : 0 < (R : ℝ) * (S.L : ℝ) ^ e := sep_pos
  rw [mul_div_assoc', div_le_iff₀ hϱ]
  calc Real.log S.L * t ≤ ε * (R * (S.L : ℝ) ^ e) * t := mul_le_mul_of_nonneg_right hε ht
    _ = ε * t * (R * (S.L : ℝ) ^ e) := by ring

/-- **The spacing changes slowly in the weighted distance**, `a(z) ≤ L e^{ε d(x, z)} a(x)` (Core,
`lem:collar-geometry`(i), for one sequence), if `log L ≤ ε R L^e`. -/
theorem spacingAt_le_mul_exp (hε : Real.log S.L ≤ ε * (R * (S.L : ℝ) ^ e)) (x z : Site S.size) :
    D.spacingAt z ≤ S.L * Real.exp (ε * D.siteDist x z) * D.spacingAt x := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hlog : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.L_pos)
  have h₁ := (le_abs_self _).trans (D.abs_sc_sub_sc_le z x)
  rw [D.siteDist_comm z x] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hlog
  have h₃ := log_mul_div_sep_le hε (D.siteDist_nonneg x z)
  calc D.spacingAt z = Real.exp (Real.log S.L * ((D.toDomSeq.sc z : ℝ) - S.k)) :=
        S.spacing_eq_exp _
    _ ≤ Real.exp (Real.log S.L + ε * D.siteDist x z +
          Real.log S.L * ((D.toDomSeq.sc x : ℝ) - S.k)) := Real.exp_le_exp.2 (by linarith)
    _ = S.L * Real.exp (ε * D.siteDist x z) * D.spacingAt x := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hL, ← S.spacing_eq_exp, spacingAt]

variable (D) in
/-- A site of the layer `j(x)` does not lie in `Ω_{j(x)+1}`, on the torus. -/
theorem emb_notMem_toContSeq_Ω (x : Site S.size) :
    S.emb x ∉ D.toSeqDom.toContSeq.Ω (D.toDomSeq.sc x + 1) := by
  rw [D.toSeqDom.toContSeq_Ω, D.emb_mem_toSeqDom_Ω']
  exact fun h ↦ D.toDomSeq.not_mem_sc_succ x (D.mem_toDomSeq_Ω.2 h)

variable (D) in
/-- `a_{j(x)+1} = L a(x)`, on the torus. -/
theorem toContSeq_a_sc_succ (x : Site S.size) :
    D.toSeqDom.toContSeq.a (D.toDomSeq.sc x + 1) = S.L * D.spacingAt x := by
  rw [← D.toSeqDom.toContSeq.L_mul_a]
  exact congrArg ((S.L : ℝ) * ·) ((D.toSeqDom.sp_eq_aa _).symm.trans (S.sp_eq_spacing _))

variable (D) in
/-- The separation of the sequence on the torus is `R L^e`. -/
theorem toContSeq_RM : D.toSeqDom.toContSeq.RM = R * (S.L : ℝ) ^ e := by
  change ((R * S.L ^ e : ℕ) : ℝ) = _
  push_cast
  rfl

/-- **The `ℓ¹`-distance is bounded through the weighted distance**,
`|x - z|₁ ≤ L a(x) d(x, z) e^{ε d(x, z)}`, if `log L ≤ ε R L^e` (compare Core,
`lem:collar-geometry`(iii)): a path from `x` of the weighted length `r` meets no layer of an index
above `j(x) + 1 + r / (R L^e)`, so that its `ℓ¹`-length is at most `a(x) L^{1 + r / (R L^e)} r`
(upstream's `Summation.ContSeq.dist1_lt_of_wdist_lt`), for every `r > d(x, z)`. -/
theorem spacing_zero_mul_d1_le (hε : Real.log S.L ≤ ε * (R * (S.L : ℝ) ^ e)) (x z : Site S.size) :
    S.spacing 0 * d1 x z ≤
      S.L * D.spacingAt x * (D.siteDist x z * Real.exp (ε * D.siteDist x z)) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hϱ : 0 < (R : ℝ) * (S.L : ℝ) ^ e := sep_pos
  have key : ∀ r, D.siteDist x z < r →
      S.spacing 0 * d1 x z ≤ S.L * D.spacingAt x * (r * Real.exp (ε * r)) := fun r hr ↦ by
    have hr₀ := (D.siteDist_nonneg x z).trans_lt hr
    have h := D.toSeqDom.toContSeq.dist1_lt_of_wdist_lt (D.toContSeq_RM ▸ hϱ)
      (D.emb_notMem_toContSeq_Ω x) (x := S.emb z) (r := r) (by
      rw [siteDist_eq_toReal_wdist] at hr
      exact (ENNReal.lt_ofReal_iff_toReal_lt (wdist_ne_top _ _ _)).2 hr)
    replace h := (Scales.dist1_emb z x).symm.trans_lt h
    rw [Transports.d1_comm, D.toContSeq_a_sc_succ, D.toContSeq_RM] at h
    have hpow : (S.L : ℝ) ^ (r / (R * (S.L : ℝ) ^ e)) ≤ Real.exp (ε * r) := by
      rw [Real.rpow_def_of_pos hL]
      exact Real.exp_le_exp.2 (log_mul_div_sep_le hε hr₀.le)
    have hb := D.spacingAt_pos x
    calc S.spacing 0 * d1 x z = d1 x z * S.spacing 0 := mul_comm _ _
      _ ≤ S.L * D.spacingAt x * (S.L : ℝ) ^ (r / (R * (S.L : ℝ) ^ e)) * r := h.le
      _ ≤ S.L * D.spacingAt x * Real.exp (ε * r) * r := by gcongr
      _ = _ := by ring
  have hcont : Continuous fun r : ℝ ↦ S.L * D.spacingAt x * (r * Real.exp (ε * r)) := by fun_prop
  exact ge_of_tendsto ((hcont.tendsto (D.siteDist x z)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (D.siteDist x z)) key)

/-! ### Sums over the determining set -/

/-- A site is a point of the determining set of `D` if and only if its transport is one of the
determining set of `D.toSeqDom`. -/
theorem cast_mem_detB_iff {y : Site S.size} :
    y.cast D.size_eq_N0 ∈ SmallFieldBlocks.detB D.toSeqDom.toDomSeq ↔
      y ∈ SmallFieldBlocks.detB D.toDomSeq := by
  rw [SmallFieldBlocks.mem_detB_iff_bc_eq, SmallFieldBlocks.mem_detB_iff_bc_eq,
    D.bc_toSeqDom_cast]
  exact (Site.castEquiv D.size_eq_N0).injective.eq_iff

/-- A sum over the determining set of `D` is one over that of `D.toSeqDom`. -/
theorem sum_detB_cast {M : Type*} [AddCommMonoid M]
    (f : Site (SequenceAverages.N0 D.toSeqDom) → M) :
    ∑ y ∈ SmallFieldBlocks.detB D.toDomSeq, f (y.cast D.size_eq_N0) =
      ∑ y ∈ SmallFieldBlocks.detB D.toSeqDom.toDomSeq, f y :=
  Finset.sum_equiv (Site.castEquiv D.size_eq_N0) (fun _ ↦ cast_mem_detB_iff.symm)
    fun _ _ ↦ rfl

/-- **`lem:summation` over the determining set of a sequence of domains** (Core, `eq:summation`):
`∑_{y' ∈ 𝐁} e^{-αδ d(y, y')} ≤ c₁(α, δ)` for `y ∈ 𝐁` and `r₁(α, δ) ≤ R L^e` (upstream's
`SeqDom.summation_fine`). -/
theorem sum_exp_siteDist_le {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hr : summationR1 S.L α δ ≤ R * (S.L : ℝ) ^ e) {y : Site S.size}
    (hy : y ∈ SmallFieldBlocks.detB D.toDomSeq) :
    ∑ y' ∈ SmallFieldBlocks.detB D.toDomSeq, Real.exp (-(α * δ * D.siteDist y y')) ≤
      summationC1 S.L α δ := by
  have h := D.toSeqDom.summation_fine hα hδ (by push_cast; exact hr) (cast_mem_detB_iff.2 hy)
  rw [← sum_detB_cast] at h
  exact h

end DomainSeq

end WilsonLoop

end CoreLean

end
