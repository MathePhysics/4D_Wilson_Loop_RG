module

public import CoreLean.WilsonLoop.Core.StencilSymbol
public import CoreLean.WilsonLoop.Core.TorusStencil

/-!
# Maps of finite unions of cells in the charts

A map `φ` of the points of finite unions of cells which commutes with the translations of the cells
takes the position `d'` of the cell `h` to the position `δ(d')` of the cell `h + k(d')`.  For
the maps `(x, d') ↦ (ρ x + v(d'), σ(d'))` between lattices of the spacings `ρ` and `1`, with the
cells of one coarse lattice, `k` and `δ` do not depend on the size of the torus, the displacements
`k` are at most `R + 1` for `|v| ≤ R`, and at most `|D'|` positions have the same image, `D'` the
components of the source (`exists_isCellReindex_of_isAffineIntOver`).

## Main definitions

* `IsCellReindex c c' φ k δ`: the map `φ` in the charts.
* `IsCellDivision s o π`: the positions of a cell of side `s`, with offsets `o` and components `π`.

## References

* Supplement `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open AddAction

namespace CoreLean.WilsonLoop

/-- **A map of finite unions of cells in the charts** (Supplement `S-sec:symbols`, "Cosets"): it
takes the position `d'` of the cell `h` to the position `δ(d')` of the cell `h + k(d')`. -/
def IsCellReindex {n : ℕ} {D D' Y Y' : Type*} [AddAction (Site n) Y] [AddAction (Site n) Y']
    (c : FundamentalChart (Site n) D Y) (c' : FundamentalChart (Site n) D' Y') (φ : Y' → Y)
    (k : D' → Fin 4 → ℤ) (δ : D' → D) : Prop :=
  ∀ h d', φ (c'.equiv (h, d')) = c.equiv (h + fun i ↦ (k d' i : ZMod n), δ d')

/-- The map commutes with the translations. -/
theorem IsCellReindex.vadd {n : ℕ} {D D' Y Y' : Type*} [AddAction (Site n) Y]
    [AddAction (Site n) Y'] {c : FundamentalChart (Site n) D Y}
    {c' : FundamentalChart (Site n) D' Y'} {φ : Y' → Y} {k : D' → Fin 4 → ℤ} {δ : D' → D}
    (h : IsCellReindex c c' φ k δ) (g : Site n) (y : Y') : φ (g +ᵥ y) = g +ᵥ φ y := by
  obtain ⟨⟨x, d'⟩, rfl⟩ := c'.equiv.surjective y
  rw [c'.vadd_equiv, h, h, c.vadd_equiv, add_assoc]

/-- **The positions of a cell of side `s`** (Supplement `S-sec:symbols`, "Cosets"), with the integer
offsets `o` from the centre and the components `π`: every integer point with a component is, in one
way, a position displaced by `s` times an integer vector, and the offsets are at most `s / 2`. -/
structure IsCellDivision {Dc D : Type*} (s : ℕ) (o : Dc → Fin 4 → ℤ) (π : Dc → D) : Prop where
  pos : 0 < s
  exists_eq : ∀ (z : Fin 4 → ℤ) (d : D), ∃ (q : Fin 4 → ℤ) (b : Dc),
    (∀ μ, z μ = s * q μ + o b μ) ∧ π b = d
  two_mul_abs_le : ∀ b μ, 2 * |o b μ| ≤ s
  eq_of_dvd : ∀ b₁ b₂, π b₁ = π b₂ → (∀ μ, (s : ℤ) ∣ o b₁ μ - o b₂ μ) → b₁ = b₂

/-- **The maps `(x, d') ↦ (ρ x + v(d'), σ(d'))` in the charts of the cells**, for lattices with `s`
and `s'` points on a side of a cell, `s = ρ s'` (Supplement `S-sec:symbols`, "Cosets").  The data in
the charts are the same on all the tori. -/
theorem exists_isCellReindex_of_isAffineIntOver {Dc Dc' D D' : Type*} [Fintype Dc'] [Fintype D']
    [DecidableEq Dc] {s s' ρ R : ℕ} {o : Dc → Fin 4 → ℤ} {o' : Dc' → Fin 4 → ℤ} {π : Dc → D}
    {π' : Dc' → D'} (hs : ρ * s' = s) (hd : IsCellDivision s o π) (hd' : IsCellDivision s' o' π')
    (σ : D' → D) {v : D' → Fin 4 → ℤ} (hv : ∀ d μ, |v d μ| ≤ R) :
    ∃ (k : Dc' → Fin 4 → ℤ) (δ : Dc' → Dc), (∀ b μ, |k b μ| ≤ R + 1) ∧
      (∀ b, (Finset.univ.filter fun b' ↦ δ b' = b).card ≤ Fintype.card D') ∧
      ∀ {K M M' : ℕ} {Y Y' : Type*} [AddAction (Site K) Y] [AddAction (Site M) Y]
        [AddAction (Site K) Y'] [AddAction (Site M') Y'] {cc : FundamentalChart (Site K) Dc Y}
        {cf : FundamentalChart (Site M) D Y} {cc' : FundamentalChart (Site K) Dc' Y'}
        {cf' : FundamentalChart (Site M') D' Y'} (_ : cc.IsAffineIntOver cf s o π)
        (_ : cc'.IsAffineIntOver cf' s' o' π') (_ : s * K = M) {φ : Y' → Y}
        (_ : ∀ (z : Fin 4 → ℤ) d', φ (cf'.equiv ((fun μ ↦ (z μ : ZMod M')), d')) =
          cf.equiv ((fun μ ↦ ((ρ * z μ + v d' μ : ℤ) : ZMod M)), σ d')),
        IsCellReindex cc cc' φ k δ := by
  choose k δ hk hδ using fun b' : Dc' ↦
    hd.exists_eq (fun μ ↦ ρ * o' b' μ + v (π' b') μ) (σ (π' b'))
  have hs1 : (0 : ℤ) < s := by exact_mod_cast hd.pos
  have hsZ : (ρ : ℤ) * s' = s := by exact_mod_cast hs
  refine ⟨k, δ, fun b μ ↦ ?_, fun b ↦ ?_, ?_⟩
  · have h := hk b μ
    have h1 := hd.two_mul_abs_le (δ b) μ
    have h2 : (ρ : ℤ) * (2 * |o' b μ|) ≤ s := by
      rw [← hsZ]
      exact mul_le_mul_of_nonneg_left (hd'.two_mul_abs_le b μ) (Int.natCast_nonneg _)
    have h3 : (s : ℤ) * |k b μ| ≤ ρ * |o' b μ| + |v (π' b) μ| + |o (δ b) μ| := by
      calc (s : ℤ) * |k b μ| = |ρ * o' b μ + v (π' b) μ - o (δ b) μ| := by
            rw [h, add_sub_cancel_right, abs_mul, abs_of_pos hs1]
        _ ≤ |ρ * o' b μ + v (π' b) μ| + |o (δ b) μ| := abs_sub _ _
        _ ≤ _ := by
            gcongr
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, Int.natCast_nonneg ρ |> abs_of_nonneg]
    have h4 := hv (π' b) μ
    by_contra! hlt
    nlinarith [Int.natCast_nonneg (n := R)]
  · refine Finset.card_le_card_of_injOn π' (fun _ _ ↦ Finset.mem_univ _) fun b₁ h₁ b₂ h₂ h ↦
      hd'.eq_of_dvd b₁ b₂ h fun μ ↦ ?_
    have h' : δ b₁ = δ b₂ := (Finset.mem_filter.1 h₁).2.trans (Finset.mem_filter.1 h₂).2.symm
    have h1 := hk b₁ μ
    have h2 := hk b₂ μ
    rw [h', h] at h1
    refine (mul_dvd_mul_iff_left (a := (ρ : ℤ)) ?_).1 ⟨k b₁ μ - k b₂ μ, ?_⟩
    · rintro h0
      rw [h0, zero_mul] at hsZ
      exact hs1.ne hsZ
    · rw [hsZ]
      linear_combination h1 - h2
  · intro K M M' Y Y' _ _ _ _ cc cf cc' cf' hc hc' hM φ hφ h b'
    have hz : h + (fun i ↦ (k b' i : ZMod K)) =
        fun i ↦ (((h i).valMinAbs + k b' i : ℤ) : ZMod K) := funext fun i ↦ by
      rw [Pi.add_apply, Int.cast_add, ZMod.coe_valMinAbs]
    rw [hz, hc.equiv_intCast hM, hc' h b', hφ, hδ]
    refine congrArg cf.equiv (Prod.ext (funext fun μ ↦ congrArg Int.cast ?_) rfl)
    rw [← hsZ]
    have := hk b' μ
    rw [← hsZ] at this
    linear_combination this

end CoreLean.WilsonLoop
