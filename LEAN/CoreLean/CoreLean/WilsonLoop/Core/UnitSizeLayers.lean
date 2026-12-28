module

public import CoreLean.WilsonLoop.Core.CurrentMoveForms
public import CoreLean.WilsonLoop.Core.SequenceLayers

/-!
# The size of the forms of a second entry in the units of the sites and on the layers

The five numbers `eq:local-divergence-size` of the forms of a second entry are formed in the Core in
two ways: at each site `x` with its unit `a(x)` (`lem:argument-admissible`, `lem:second-pair-frame`;
`SecondEntryForms.IsOfUnitSizeOn`), and on each layer of a set with the spacing of the layer (the
conditions of `def:pair-space-layers`, whose layers are `layerOf`).  Here they are compared.

## Main statements

* `SecondEntryForms.IsOfUnitSizeOn.of_sc_le`: the numbers for a sequence whose scales are smaller,
  as for smaller domains (`SecondEntryForms.IsOfUnitSizeOn.of_Ω_subset`).
* `SecondEntryForms.IsOfUnitSizeOn.isOfSizeOn_layerOf`: the numbers on the layers `X_m`, `m ≤ n`,
  with the same bound.
* `SecondEntryForms.isOfUnitSizeOn_iff_forall_layerOf`: the two are equivalent if `X` does not meet
  `Ω_{n+1}`.

## Implementation notes

The top layer `X_n = X ∩ Ω_n` also contains the sites of `Ω_{n+1}`, whose unit is larger than `a_n`.
The first statement holds for them too, since the numbers decrease with the unit.  Without such
sites the unit of a site in its layer is `a(x)`, so no factor is lost in either direction.

## References

* Core `eq:local-divergence-size`, `def:pair-space-layers`, `lem:argument-admissible`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.SecondEntryForms

open Blocks

variable {N : ℕ} {S : Scales} {e R e' R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {F : SecondEntryForms N S.size} {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}
  {U : Config N S.size} {X T : Finset (Site S.size)} {β γ : ℝ} {n : ℕ}

/-- The numbers at the sites of `T ⊆ X` at a scale which is at most the scale of each of them. -/
theorem IsOfUnitSizeOn.isOfSizeOn (h : F.IsOfUnitSizeOn D U X β γ) (hβ : 0 ≤ β) {m : ℕ}
    (hT : T ⊆ X) (hm : ∀ x ∈ T, m ≤ D.toDomSeq.sc x) : F.IsOfSizeOn U X T m β γ :=
  .of_forall_mem fun x hx ↦ ⟨{x}, mem_singleton_self x, by
    have hx' := h x (hT hx)
    have hγ : 0 ≤ γ := (by positivity : (0 : ℝ) ≤ _).trans
      (hx'.ψ_le x (mem_singleton_self x) (hT hx))
    have h₀ := S.spacing_pos (D.toDomSeq.sc x)
    refine (hx'.of_scale_le (hm x hx) hγ hβ).mono_const (mul_le_of_le_one_left hγ ?_)
    exact pow_le_one₀ (div_nonneg (S.spacing_pos m).le h₀.le)
      ((div_le_one h₀).2 (S.spacing_monotone (hm x hx)))⟩

/-- **The numbers in the units of another sequence of domains**, in which every site of `X` has at
most the scale which it has in the first one. -/
theorem IsOfUnitSizeOn.of_sc_le (h : F.IsOfUnitSizeOn D U X β γ) (hβ : 0 ≤ β)
    (hD : ∀ x ∈ X, D'.toDomSeq.sc x ≤ D.toDomSeq.sc x) : F.IsOfUnitSizeOn D' U X β γ :=
  fun x hx ↦ h.isOfSizeOn hβ (singleton_subset_iff.2 hx) fun y hy ↦ by
    obtain rfl := mem_singleton.1 hy
    exact hD y hx

/-- **The numbers in the units of a sequence with smaller domains.** -/
theorem IsOfUnitSizeOn.of_Ω_subset (h : F.IsOfUnitSizeOn D U X β γ) (hβ : 0 ≤ β)
    (hD : ∀ i, D'.Ω i ⊆ D.Ω i) : F.IsOfUnitSizeOn D' U X β γ :=
  h.of_sc_le hβ fun x _ ↦ (D.toDomSeq.mem_iff x _).1 (D.mem_toDomSeq_Ω.2
    (hD _ (mem_sdiff.1 (D'.mem_sdiff_sc x)).1))

/-- **From the units of the sites to the layers** (Core `lem:argument-admissible` and
`def:pair-space-layers`): numbers which are at most `γ` in the units `a(x)` are at most `γ` on each
layer `X_m`, `m ≤ n`, at the scale `m`. -/
theorem IsOfUnitSizeOn.isOfSizeOn_layerOf (h : F.IsOfUnitSizeOn D U X β γ) (hβ : 0 ≤ β) (n : ℕ) :
    ∀ m ≤ n, F.IsOfSizeOn U X (layerOf D.Ω n X m) m β γ := fun _ hm ↦
  h.isOfSizeOn hβ (layerOf_subset _ _ _ _) fun _ hx ↦ D.le_sc_of_mem_layerOf hm hx

/-- **The units of the sites and the layers give the same condition** on a set `X` which does not
meet `Ω_{n+1}`: the unit of a site in its layer is `a(x)`, at the top layer too. -/
theorem isOfUnitSizeOn_iff_forall_layerOf (hβ : 0 ≤ β) (hn : Disjoint X (D.Ω (n + 1))) :
    F.IsOfUnitSizeOn D U X β γ ↔ ∀ m ≤ n, F.IsOfSizeOn U X (layerOf D.Ω n X m) m β γ :=
  ⟨fun h ↦ h.isOfSizeOn_layerOf hβ n, fun h _ hx ↦
    have ⟨hle, hmem⟩ := D.mem_layerOf_sc hx (disjoint_left.1 hn hx)
    (h _ hle).mono subset_rfl (singleton_subset_iff.2 hmem)⟩

end CoreLean.WilsonLoop.SecondEntryForms
