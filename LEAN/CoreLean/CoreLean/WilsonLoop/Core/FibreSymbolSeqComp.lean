module

public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.OneLoopCosets
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ComplexificationTranslation

/-!
# The symbol of a composite of steps

Supplement `S-sec:symbols`, "Symbols": the composite `Q_j = Q̃_{j-1} ⋯ Q̃_0` of steps between the
levels of a tower, each commuting with the translations of the top lattice and with a symbol
`σ_i(p)`, has the composite symbol `σ_{j-1}(p) ⋯ σ_0(p)` (`HasFibreSymbol.comp`).

The steps are real maps `T_{m,i}` between the `ℓ²` fields `PiLp 2 (X_{m,i} → E₀)` of the levels
`i ≤ k` of a family of tori, with values in a real form `E₀` of `V₀`, and their complex extensions
are read in charts `c_{m,i}` whose cells `D_i` do not depend on the torus.  If the steps commute
with the translations and their extensions have continuous symbols, periodic modulo `2πℤ^d`, so
has the extension of each composite `seqComp T_m j`, `j ≤ k`; the composite symbol is onto
wherever the symbols of the steps are.

## Main statements

* `exists_hasFibreSymbol_seqComp`: the composite of the steps has a continuous periodic symbol,
  onto where the symbols of the steps are.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:linear-setting`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

variable {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ m, NeZero (K m)]
  {E₀ V₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [AddCommGroup V₀]
  [Module ℂ V₀] [Module.Finite ℂ V₀] {D : ℕ → Type*} [∀ i, Finite (D i)]
  {X : α → ℕ → Type*} [∀ m i, AddAction (Fin d → ZMod (K m)) (X m i)]

/-- **The composite of steps with symbols has the composite symbol** (Supplement `S-sec:symbols`,
"Symbols"; `S-eq:linear-setting`, `Q_j = Q̃_{j-1} ⋯ Q̃_0`).  Let `T_{m,i}`, `i < k`, be real maps
between the `ℓ²` fields of the levels `i` and `i + 1` of a family of tori, which eventually commute
with the translations, and whose complex extensions have symbols `σ_i` in the charts `c_{m,i}` of
the levels, continuous and periodic modulo `2πℤ^d`.  Then for every `j ≤ k` the complex extension
of the composite `seqComp T_m j` has a symbol `q` from the cells of the level `0` to those of the
level `j`, continuous and periodic, which is onto at every momentum if the `σ_i` are
(`HasFibreSymbol.comp`, `isIntertwiningMap_seqComp`). -/
theorem exists_hasFibreSymbol_seqComp (e₀ : RealForm E₀ V₀) {k : ℕ}
    {c : ∀ m i, i ≤ k → FundamentalChart (Fin d → ZMod (K m)) (D i) (X m i)}
    {T : ∀ m i, (PiLp 2 fun _ : X m i ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : X m (i + 1) ↦ E₀)}
    (hT : ∀ᶠ m in l, ∀ i < k, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m i)).IsIntertwiningMap
      (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m (i + 1))) (T m i))
    (σ : ∀ i, i < k → EuclideanSpace ℝ (Fin d) → (D i → V₀) →ₗ[ℂ] (D (i + 1) → V₀))
    (hσ : ∀ i (hi : i < k), HasFibreSymbol l (fun m ↦ c m i hi.le) (fun m ↦ c m (i + 1) hi)
      (fun m ↦ (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2) (T m i))
      (σ i hi))
    (hσc : ∀ i (hi : i < k), Continuous (σ i hi))
    (hσp : ∀ i (hi : i < k), ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin d) Real.pi, ∀ p,
      σ i hi (p + ℓ) = σ i hi p) :
    ∀ j (hj : j ≤ k), ∃ q : EuclideanSpace ℝ (Fin d) → (D 0 → V₀) →ₗ[ℂ] (D j → V₀),
      HasFibreSymbol l (fun m ↦ c m 0 (Nat.zero_le k)) (fun m ↦ c m j hj)
        (fun m ↦ (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2)
          (seqComp (T m) j)) q ∧
      Continuous q ∧ (∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin d) Real.pi, ∀ p, q (p + ℓ) = q p) ∧
      ((∀ i (hi : i < k) p, Function.Surjective (σ i hi p)) → ∀ p, Function.Surjective (q p))
  | 0, _ => ⟨fun _ ↦ LinearMap.id, by
      simpa only [seqComp_zero, RealForm.extendHom_self, RealForm.extend_id] using
        HasFibreSymbol.id l fun m ↦ c m 0 (Nat.zero_le k),
      continuous_const, fun _ _ _ ↦ rfl, fun _ _ ↦ Function.surjective_id⟩
  | j + 1, hj => by
    obtain ⟨q, hq, hc, hper, hsurj⟩ :=
      exists_hasFibreSymbol_seqComp e₀ hT σ hσ hσc hσp j (Nat.le_of_succ_le hj)
    refine ⟨fun p ↦ σ j hj p ∘ₗ q p, ?_, (hσc j hj).linearMap_comp hc,
      fun ℓ hℓ p ↦ by simp only [hper ℓ hℓ, hσp j hj ℓ hℓ],
      fun hs p ↦ (hs j hj p).comp (hsurj hs p)⟩
    have := hq.comp (hσ j hj) <| hT.mono fun m hm ↦
      (isIntertwiningMap_seqComp (ρ := fun i ↦ translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m i))
        fun i hi ↦ hm i (hi.trans_le (Nat.le_of_succ_le hj))).extendHom_translationL2 e₀ e₀
    simpa only [seqComp_succ, RealForm.extendHom_comp _ (RealForm.piLp (fun _ : X _ j ↦ e₀) 2)]
      using this

end CoreLean.WilsonLoop
