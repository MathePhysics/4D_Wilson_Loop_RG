module

public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.LocalisedComparison

/-!
# The background of a term is regular in every layer

Core, `prop:history-regular`: the data of a term of a density of an order `n ≥ 1` are regular in every layer, and the plaquettes of the background in the domain `Ω_l` of its label are at most `α_l(a₀/a_l)²`,
with a number `α_l` for each layer. The numbers of the lower layers are those of their own scale, not of the scale `n`: the pairs of the constructions over the label are formed with the radii of
each layer. Both properties are clauses of the class of densities, since they are inherited from the old term along a step.

## Main definitions

* `DomainSeq.LayerPlaq`: the plaquettes of a gauge field on `W` in the domains of a sequence.
* `DomainSeq.LowestPlaq`: the same plaquettes, bounded by the number of the lowest layer which contains a corner.
* `CoreTerm.HasRegularLayers`: the clause of the class.

## References

* Core `prop:history-regular`, `def:chain-pairs`, `thm:step-density`.
-/

@[expose] public section

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open BlockHolonomies Lattices SeqDom

variable {N : ℕ} {G : GaugeGroup N}

/-- **The plaquettes of a gauge field on `W` in the layers of a sequence**: those with all corners in `W ∩ Ω_l`, `l ≤ n`, are at most `α_l(a₀/a_l)²`. -/
def DomainSeq.LayerPlaq {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (W : Finset (Site S.size)) (n : ℕ) (α : ℕ → ℝ) (U : GField G S.size) : Prop :=
  ∀ l ≤ n, PlaqBoundHS U.toConfig ((W ∩ D.Ω l : Finset (Site S.size)) : Set (Site S.size)) (α l * (S.spacing 0 / S.spacing l) ^ 2)

/-- The bounds hold with larger numbers, on smaller sets, and for sequences with smaller domains. -/
theorem DomainSeq.LayerPlaq.mono {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {W W' : Finset (Site S.size)}
    {n n' : ℕ} {α α' : ℕ → ℝ} {U : GField G S.size} (h : D.LayerPlaq W n α U) (hn : n' ≤ n) (hW : W' ⊆ W) (hΩ : ∀ l ≤ n', D'.Ω l ⊆ D.Ω l) (hα : ∀ l ≤ n', α l ≤ α' l) :
    D'.LayerPlaq W' n' α' U := by
  intro l hl μ ν x hx
  have hsub : ((W' ∩ D'.Ω l : Finset (Site S.size)) : Set (Site S.size)) ⊆ ((W ∩ D.Ω l : Finset (Site S.size)) : Set (Site S.size)) :=
    Finset.coe_subset.2 (Finset.inter_subset_inter hW (hΩ l hl))
  exact (h l (hl.trans hn) μ ν x ⟨hsub hx.1, hsub hx.2.1, hsub hx.2.2.1, hsub hx.2.2.2⟩).trans (mul_le_mul_of_nonneg_right (hα l hl) (sq_nonneg _))

/-- The bounds in the language of the sequence `T` on its own lattice. -/
theorem DomainSeq.LayerPlaq.cast {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {n : ℕ} {α : ℕ → ℝ} {U : GField G S.size}
    (h : D.LayerPlaq W n α U) {l : ℕ} (hl : l ≤ n) :
    PlaqBoundHS (U.toConfig.cast D.size_eq_N0) (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) ∩ D.toSeqDom.toDomSeq.Ω l)
      (α l * (SequenceAverages.a0 D.toSeqDom / sp D.toSeqDom.L D.toSeqDom.k l) ^ 2) := by
  have h3 : SequenceAverages.a0 D.toSeqDom / sp D.toSeqDom.L D.toSeqDom.k l = S.spacing 0 / S.spacing l := by
    show eta S.L S.k / sp S.L S.k l = _
    rw [S.eta_eq_spacing_zero, S.sp_eq_spacing]
  have hef : ∀ w : Site S.size, D.toSeqDom.ef (w.cast D.size_eq_N0) = S.emb w := fun w => by rw [D.ef_eq_emb, Site.cast_symm_cast]
  have hmem : ∀ w : Site S.size, w.cast D.size_eq_N0 ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) ∩ D.toSeqDom.toDomSeq.Ω l →
      w ∈ ((W ∩ D.Ω l : Finset (Site S.size)) : Set (Site S.size)) := fun w hw => by
    have h1 : S.emb w ∈ D.toSeqDom.Ω l := (hef w) ▸ hw.2
    exact Finset.mem_coe.2 (Finset.mem_inter.2 ⟨Finset.mem_coe.1 (Site.cast_mem_image_cast.1 hw.1), D.emb_mem_toSeqDom_Ω.1 h1⟩)
  rw [h3, ← GField.toConfig_cast, plaqBoundHS_cast_iff]
  intro μ ν w hw
  exact h l hl μ ν w ⟨hmem _ hw.1, hmem _ hw.2.1, hmem _ hw.2.2.1, hmem _ hw.2.2.2⟩

/-- **The plaquettes of a gauge field on `W` by their lowest layer** (Core, `prop:history-regular`, the numbers `A_l(U)`): those with all corners in `W ∩ Ω_l` and not all in `Ω_{l+1}`, `l ≤ n`, are at
most `α_l(a₀/a_l)²`. -/
def DomainSeq.LowestPlaq {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (W : Finset (Site S.size)) (n : ℕ) (α : ℕ → ℝ) (U : GField G S.size) : Prop :=
  ∀ l ≤ n, ∀ (μ ν : Fin 4) (x : Site S.size), plaqCorners x μ ν ⊆ W ∩ D.Ω l → ¬ plaqCorners x μ ν ⊆ D.Ω (l + 1) →
    hs ((CoreLean.plaq U.toConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α l * (S.spacing 0 / S.spacing l) ^ 2

/-- The bounds hold with larger numbers and on smaller sets. -/
theorem DomainSeq.LowestPlaq.mono {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W W' : Finset (Site S.size)} {n : ℕ} {α α' : ℕ → ℝ} {U : GField G S.size}
    (h : D.LowestPlaq W n α U) (hW : W' ⊆ W) (hα : ∀ l ≤ n, α l ≤ α' l) : D.LowestPlaq W' n α' U :=
  fun l hl μ ν x hx hx' => (h l hl μ ν x (hx.trans (Finset.inter_subset_inter_right hW)) hx').trans (mul_le_mul_of_nonneg_right (hα l hl) (sq_nonneg _))

/-- **The bounds by the lowest layer give those in the domains**, if the numbers of the higher layers are, in the units of a layer, at most the number of this layer, and `Ω_{n+1}` is empty. -/
theorem DomainSeq.LowestPlaq.layerPlaq {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)} {n : ℕ} {α α' : ℕ → ℝ} {U : GField G S.size}
    (h : D.LowestPlaq W n α U) (hn : D.Ω (n + 1) = ∅) (hα : ∀ l i, l ≤ i → i ≤ n → α i * (S.spacing 0 / S.spacing i) ^ 2 ≤ α' l * (S.spacing 0 / S.spacing l) ^ 2) :
    D.LayerPlaq W n α' U := by
  intro l hl μ ν x hx
  have hx' : plaqCorners x μ ν ⊆ W ∩ D.Ω l := plaqIn_coe_iff.1 hx
  have key : ∀ m i, i + m = n → l ≤ i → plaqCorners x μ ν ⊆ W ∩ D.Ω i →
      hs ((CoreLean.plaq U.toConfig μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α' l * (S.spacing 0 / S.spacing l) ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro i hi hli hxi
      obtain rfl : i = n := hi
      refine (h i le_rfl μ ν x hxi fun h1 => ?_).trans (hα l i hli le_rfl)
      rw [hn] at h1
      exact Finset.notMem_empty _ (h1 (plaqCorners_subset_iff.1 subset_rfl).1)
    | succ m ih =>
      intro i hi hli hxi
      by_cases h1 : plaqCorners x μ ν ⊆ D.Ω (i + 1)
      · exact ih (i + 1) (by omega) (hli.trans (Nat.le_succ i)) (Finset.subset_inter (hxi.trans Finset.inter_subset_left) h1)
      · exact (h i (by omega) μ ν x hxi h1).trans (hα l i hli (by omega))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hl
  exact key m l hm.symm le_rfl hx'

/-- **The data of the term and its background are regular in every layer** (Core, `prop:history-regular`), at the fields of the history set at which `χ_n(Ω_n)` does not vanish: the plaquettes of the data
of the layer `j` are at most `δ_j`, and those of the background with the lowest layer `l` at most `α_l(a₀/a_l)²`. The numbers of a layer are those of its own scale: with one constant for all the layers
the constant would grow in every step. A term of the order `0` satisfies no condition: no test restricts its field. -/
def CoreTerm.HasRegularLayers [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G) (δ α : ℕ → ℝ) : Prop :=
  1 ≤ n → ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    (∀ j (hj : j ≤ C.k), j ≤ n → ∀ p ∈ t.label.toDomainSeq.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ t.label.supportPlus →
      (plaqDev (dataPlaqField c.hr t.label.toDomainSeq (t.data x) j hj) p : ℝ) ≤ δ j) ∧
    t.label.toDomainSeq.LowestPlaq t.label.supportPlus n α (t.backgroundField x)

/-- The clause holds with larger numbers. -/
theorem CoreTerm.HasRegularLayers.mono [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {δ δ' α α' : ℕ → ℝ}
    (h : t.HasRegularLayers c δ α) (hδ : ∀ j ≤ n, δ j ≤ δ' j) (hα : ∀ l ≤ n, α l ≤ α' l) : t.HasRegularLayers c δ' α' :=
  fun hn x hx hχ => ⟨fun j hj hjn p hp hpW => ((h hn x hx hχ).1 j hj hjn p hp hpW).trans (hδ j hjn), (h hn x hx hχ).2.mono subset_rfl hα⟩

/-- **The data are regular with one constant** which is at least the numbers of the layers. -/
theorem CoreTerm.HasRegularLayers.dataRegular [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {δ α : ℕ → ℝ}
    (h : t.HasRegularLayers c δ α) (hn : 1 ≤ n) {ε : ℝ} (hδ : ∀ j ≤ n, δ j ≤ ε) : t.DataRegular c ε := by
  intro x hx hχ j hj p hp hpW
  rcases le_or_gt j n with hjn | hjn
  · exact ((h hn x hx hχ).1 j hj hjn p hp hpW).trans (hδ j hjn)
  · obtain ⟨y, -, hy⟩ := (t.label.toDomainSeq.mem_layerPlaquettes.1 hp).2.1
    exact absurd hy (by simp [Label.toDomainSeq, t.label.Ω_of_lt j hjn])

/-- **The background is regular in every layer of the label**, with the bounds in the domains. -/
theorem CoreTerm.HasRegularLayers.layerPlaq [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {δ α α' : ℕ → ℝ}
    (h : t.HasRegularLayers c δ α) (hn : 1 ≤ n) (hα : ∀ l i, l ≤ i → i ≤ n → α i * (C.spacing 0 / C.spacing i) ^ 2 ≤ α' l * (C.spacing 0 / C.spacing l) ^ 2)
    {x : t.Field} (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) : t.label.toDomainSeq.LayerPlaq t.label.supportPlus n α' (t.backgroundField x) :=
  (h hn x hx hχ).2.layerPlaq (t.label.Ω_of_lt (n + 1) (Nat.lt_succ_self n)) hα

end WilsonLoop

end CoreLean

end
