module

public import CoreLean.RetainedMinimalOrbitCover
public import CoreLean.RetainedPairGeometry
public import CoreLean.WilsonLoop.Core.DivergenceForm

/-!
# Upstream's boxes of pairs of sites and the Hölder bounds on a set

The Hölder numbers of the Core's `def:local-divergence-form` count a pair of sites `x ≠ x'` of a
domain `X` when the smallest rectangular box containing the cells of the two values lies in `X`.
Upstream forms this box as a set of real points of the torus (`RetainedSmallField.pairBox`, from
the representative `δ` of `x' - x` of least norm and the offsets `O` of the cell), ours as the box
hull in `ℤ⁴` of `O ∪ (δ + O)`, read at `x` (`HolderBoundOn`, `boxHull`, `displacement`).  This file
shows that a real box in `X` has the sites of the hull in `X`, and that our Hölder bounds on the
fine sites of `X` bound upstream's restricted Hölder numbers (`holderNormOn`) on `X`.

## Main statements

* `CoreLean.WilsonLoop.mem_Icc_of_mem_boxHull_union_vadd`: the coordinates of a point of the hull
  of `O ∪ (d + O)` lie between those of upstream's box.
* `CoreLean.WilsonLoop.ofs_mem_fineSet_of_pairBox_subset`: when upstream's box of `x, x'` lies in
  a set `X` of the torus, the sites of the hull read at `x` are fine sites of `X`.
* `CoreLean.WilsonLoop.HolderBoundOn.holderNormOn_le`: our Hölder bound on the fine sites of `X`
  bounds upstream's Hölder number restricted to pairs whose boxes lie in `X`;
  `HolderBoundOn.of_holderNormOn_le`, conversely, upstream's restricted Hölder number bounds ours
  when the pairs whose hulls lie in `X` are counted.
* `CoreLean.WilsonLoop.plaqCell_eq_squareOffsets`: our cells of a `2`-form are upstream's.

## References

* Core `def:local-divergence-form`, `eq:holder`.
-/

@[expose] public section

open Finset

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField Transports LatticePaths Blocks

/-- **The coordinates of a point of the hull of `O ∪ (d + O)`** lie between `min(0, d_ν) + min O_ν`
and `max(0, d_ν) + max O_ν`: the bounds of upstream's box of a pair (`pairBox`). -/
theorem mem_Icc_of_mem_boxHull_union_vadd {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty)
    {d z : Fin 4 → ℤ} (hz : z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (d +ᵥ (O : Set (Fin 4 → ℤ)))))
    (ν : Fin 4) :
    z ν ∈ Set.Icc (min 0 (d ν) + O.inf' hO (fun o ↦ o ν))
      (max 0 (d ν) + O.sup' hO (fun o ↦ o ν)) := by
  obtain ⟨p, hp, p', hp', h₁, h₂⟩ := hz ν
  constructor
  · refine le_trans ?_ h₁
    rcases hp with hp | ⟨o, ho, rfl⟩
    · have := O.inf'_le (fun o ↦ o ν) (mem_coe.1 hp)
      have := min_le_left 0 (d ν)
      linarith
    · have := O.inf'_le (fun o ↦ o ν) (mem_coe.1 ho)
      have := min_le_right 0 (d ν)
      simp only [vadd_eq_add, Pi.add_apply]
      linarith
  · refine h₂.trans ?_
    rcases hp' with hp' | ⟨o, ho, rfl⟩
    · have := O.le_sup' (fun o ↦ o ν) (mem_coe.1 hp')
      have := le_max_left 0 (d ν)
      linarith
    · have := O.le_sup' (fun o ↦ o ν) (mem_coe.1 ho)
      have := le_max_right 0 (d ν)
      simp only [vadd_eq_add, Pi.add_apply]
      linarith

/-- **A point between the bounds of upstream's box lies in the hull of `O ∪ (d + O)`**: the
converse of `mem_Icc_of_mem_boxHull_union_vadd`, the bounds being attained in `O` or `d + O`. -/
theorem mem_boxHull_union_vadd_of_forall_mem_Icc {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty)
    {d z : Fin 4 → ℤ}
    (hz : ∀ ν, z ν ∈ Set.Icc (min 0 (d ν) + O.inf' hO (fun o ↦ o ν))
      (max 0 (d ν) + O.sup' hO (fun o ↦ o ν))) :
    z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (d +ᵥ (O : Set (Fin 4 → ℤ)))) := by
  intro ν
  obtain ⟨h₁, h₂⟩ := hz ν
  obtain ⟨o, ho, heo⟩ := O.exists_mem_eq_inf' hO (fun o ↦ o ν)
  obtain ⟨o', ho', heo'⟩ := O.exists_mem_eq_sup' hO (fun o ↦ o ν)
  have hv (o : Fin 4 → ℤ) (ho : o ∈ O) : d + o ∈ d +ᵥ (O : Set (Fin 4 → ℤ)) := ⟨o, ho, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact if 0 ≤ d ν then o else d + o
  · split_ifs
    exacts [Or.inl ho, Or.inr (hv o ho)]
  · exact if d ν ≤ 0 then o' else d + o'
  · split_ifs
    exacts [Or.inl ho', Or.inr (hv o' ho')]
  · split_ifs with h
    · rw [min_eq_left h, heo] at h₁
      simpa using h₁
    · rw [min_eq_right (le_of_not_ge h), heo] at h₁
      simpa using h₁
  · split_ifs with h
    · rw [max_eq_left h, heo'] at h₂
      simpa using h₂
    · rw [max_eq_right (le_of_not_ge h), heo'] at h₂
      simpa using h₂

variable {S : SeqDom}

/-- **A box of upstream's Hölder numbers in `X` has the sites of its hull in `X`**: if upstream's
box `pairBox` of the cells with the offsets `O` at `x` and `x'` lies in a set `X` of the torus,
every site `x + z`, `z` in the box hull of `O ∪ (δ + O)` with `δ` the displacement from `x` to
`x'`, is a fine site of `X`: its point `(x + z) a₀` is a point of the real box. -/
theorem ofs_mem_fineSet_of_pairBox_subset {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty)
    {x x' : Site (SequenceAverages.N0 S)} {X : Set (Tor (ellT S.L S.mT))}
    (h : pairBox S O hO x x' ⊆ X)
    {z : Fin 4 → ℤ}
    (hz : z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ))))) :
    ofs x z ∈ fineSet S X := by
  -- the site `x + z` is the reduction of the point `x + z` of the covering space
  set y : Fin 4 → ℤ := fun ν ↦ ((x ν).val : ℤ) + z ν
  have hy : ofs x z = RetainedGauge.reduceCover (SequenceAverages.N0 S) y := by
    funext ν
    simp [y, ofs, RetainedGauge.reduceCover]
  refine h ⟨fun ν ↦ a0 S * (y ν : ℝ), fun ν ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_Icc_of_mem_boxHull_union_vadd hO hz ν
    have h₁' : ((min 0 (displacement x x' ν) + O.inf' hO (fun o ↦ o ν) : ℤ) : ℝ) ≤ z ν := by
      exact_mod_cast h₁
    have h₂' :
        (z ν : ℝ) ≤ ((max 0 (displacement x x' ν) + O.sup' hO (fun o ↦ o ν) : ℤ) : ℝ) := by
      exact_mod_cast h₂
    have hy' : (y ν : ℝ) = (x ν).val + z ν := by push_cast [y]; rfl
    beta_reduce
    rw [hy']
    exact ⟨mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁') (a0_pos S).le,
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂') (a0_pos S).le⟩
  · rw [hy, RetainedVariational.minimalOrbit_coverProjection_reduce]
    rfl

/-- **Our Hölder bound bounds upstream's restricted Hölder number** (Core, `eq:holder`,
`def:local-divergence-form`): for a set `X'` of the torus whose fine sites lie in `X`,
components `f i` with the cells of offsets `O i ∋ 0`, and a property `P` of the pairs whose boxes
(`pairBox`) lie in `X'`, a Hölder bound `c ≥ 0` of `f` on `X` (`HolderBoundOn`, at the scale
`L^j`) bounds upstream's Hölder number of `f` restricted to `P` (`holderNormOn`). -/
theorem HolderBoundOn.holderNormOn_le {N : ℕ} {V : Config N (SequenceAverages.N0 S)}
    {X : Finset (Site (SequenceAverages.N0 S))}
    {X' : Set (Tor (ellT S.L S.mT))} (hX : fineSet S X' ⊆ X) {ι : Type*} [Finite ι]
    {O : ι → Finset (Fin 4 → ℤ)} (hO : ∀ i, (O i).Nonempty) (h0 : ∀ i, (0 : Fin 4 → ℤ) ∈ O i)
    {f : ι → Form0 N (SequenceAverages.N0 S)} {j : ℕ} {c β : ℝ} (hc : 0 ≤ c)
    (hF : HolderBoundOn V X X (S.L ^ j) (fun i ↦ (O i : Set (Fin 4 → ℤ))) f c β)
    {P : ι → Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → Prop}
    (hP : ∀ i x x', P i x x' → pairBox S (O i) (hO i) x x' ⊆ X') :
    holderNormOn S.L j V β f P ≤ c := by
  refine (holderNormOn_le_iff hc).2 fun i x x' γ hPi hne hd hγ ↦ ?_
  have hmem : ∀ z ∈ boxHull ((O i : Set (Fin 4 → ℤ)) ∪
      (displacement x x' +ᵥ (O i : Set (Fin 4 → ℤ)))), ofs x z ∈ X := fun z hz ↦
    hX (ofs_mem_fineSet_of_pairBox_subset (hO i) (hP i x x' hPi) hz)
  have hx : x ∈ X := by
    simpa [ofs_zero] using hmem 0 (subset_boxHull _ (Or.inl (h0 i)))
  have hx' : x' ∈ X := by
    have hδ : displacement x x' ∈ displacement x x' +ᵥ (O i : Set (Fin 4 → ℤ)) :=
      ⟨0, h0 i, by simp⟩
    simpa using hmem _ (subset_boxHull _ (Or.inr hδ))
  rw [term_le_iff hne S.Lpos]
  have := hF i x x' γ hx hx' hγ (d1_pos hne) hd hmem
  push_cast at this
  rwa [mul_comm]

/-- The cells of the components of a `2`-form, `plaqCell`, are upstream's offsets of a square,
`squareOffsets`. -/
theorem plaqCell_eq_squareOffsets :
    (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2) =
      fun i ↦ ((squareOffsets i.1 i.2 : Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) := by
  funext i
  ext z
  simp [plaqCell, squareOffsets]

/-- The cell of the components of a `0`-form, `siteCell`, is upstream's offsets of a site,
`siteOffsets`. -/
theorem siteCell_eq_siteOffsets :
    (fun _ : Unit ↦ siteCell) = fun _ ↦ ((siteOffsets : Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) := by
  funext _
  ext z
  simp [siteCell, siteOffsets]

/-- **Upstream's restricted Hölder number bounds our Hölder bound**, the converse of
`HolderBoundOn.holderNormOn_le` (Core, `eq:holder`, `def:local-divergence-form`): if upstream's
Hölder number of `f` restricted to the pairs with the property `P` is at most `c ≥ 0`, and every
pair of distinct sites whose box hull of the cells `O i` lies in `X` has the property `P` (for
the components which do not vanish), then `c` is a Hölder bound of `f` on `X`. -/
theorem HolderBoundOn.of_holderNormOn_le {N n : ℕ} [NeZero n] {L j : ℕ} (hL : 0 < L)
    {V : Config N n} {X : Finset (Site n)} {ι : Type*} [Finite ι] {O : ι → Set (Fin 4 → ℤ)}
    {f : ι → Form0 N n} {c β : ℝ} (hc : 0 ≤ c) {P : ι → Site n → Site n → Prop}
    (h : holderNormOn L j V β f P ≤ c)
    (hP : ∀ i x x', f i ≠ 0 → x ≠ x' →
      (∀ z ∈ boxHull (O i ∪ (displacement x x' +ᵥ O i)), ofs x z ∈ X) → P i x x') :
    HolderBoundOn V X X (L ^ j) O f c β := by
  intro i x x' γ _ _ hγ h0 hs hX
  by_cases hf : f i = 0
  · simp only [hf, Pi.zero_apply, Ad, mul_zero, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg hc (Real.rpow_nonneg (by positivity) _)
  have hne : x ≠ x' := fun e ↦ by subst e; simp [d1_self] at h0
  have ht := (holderNormOn_le_iff hc).1 h i x x' γ (hP i x x' hf hne hX) hne hs hγ
  rw [term_le_iff hne hL] at ht
  push_cast
  rwa [mul_comm]

end WilsonLoop

end CoreLean
