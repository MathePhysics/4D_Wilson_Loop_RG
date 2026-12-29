module

public import CoreLean.WilsonLoop.Core.ChainTorusSides
public import CoreLean.WilsonLoop.Core.CoarsePlaneWave
public import CoreLean.WilsonLoop.Core.OmittedMomenta
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochRestrict
public import CoreLean.WilsonLoop.Lattice.ConfigCastGroup

/-!
# The fibres of a finer lattice above the multiples of a coarse quasi-momentum

Supplement `S-prop:one-loop-window`, Step 2: "each coset of `T^{(k)}` is a union of fibres of that
level, and the sum over the cosets of `T^{(k)}` is the sum over `l` of the sums of the level at the
external momentum `p₀ + l`, over the quasi-momenta of the level which lie above the quasi-momenta of
`T^{(k)}` outside `ℤp₀`.  Besides `ℤ(p₀ + l)` these sums omit a set of points which does not depend
on `m` and avoids the singular points of the integrands of the level, where these integrands are
therefore bounded."

Let `φ : H →+ G` read the translations of a coarse lattice on a finer one, and `ψ_θ` a character
of the finer lattice above the character `ψ_q = ψ_θ ∘ φ` of the coarse one.  The characters `χ`
with `χ ∘ φ ∉ ℤψ_q`, those above the coarse cosets `𝒪 ≠ ℤp`, lie outside `ℤψ_θ`; so a sum over the
former differs from the sum over `χ ∉ ℤψ_θ` by the sum over the characters above `ℤψ_q` outside
`ℤψ_θ` (`AddChar.sum_compAddMonoidHom_not_mem_sub_sum_not_mem`).  On the tori of a chain these
omitted characters have momenta on a lattice which does not depend on the torus
(`Scales.torusMomentum_mem_torusMomenta_of_mem_zmultiples`), so that, the integrands being bounded
there, they do not contribute to the limits of the means
(`Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain`).

## Main statements

* `AddChar.sum_compAddMonoidHom_not_mem_sub_sum_not_mem`: the sum over the characters above the
  coarse cosets `𝒪 ≠ ℤψ_q` minus the sum over `χ ∉ ℤψ_θ` is minus the sum over the characters above
  `ℤψ_q` outside `ℤψ_θ`.
* `CoreLean.WilsonLoop.sum_filter_planeWave`, `sum_not_mem_zmultiples_planeWave_cast`: sums over
  the characters of a torus as sums over its labels, and along the transport of the labels.
* `Scales.torusMomentum_mem_torusMomenta_of_mem_zmultiples`: the quasi-momenta of `T^{(j)}` above
  the multiples of a coarse quasi-momentum lie on every lattice `(2π/N₀)ℤ^4` which contains the
  quasi-momentum `p_θ` above it and `(2π/L^{i-j})ℤ^4`.
* `Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain`: along the chain, the fibres above
  `ℤψ_q` outside `ℤψ_θ` do not contribute to the limits of the means of functions bounded at each
  of their momenta.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:one-loop-window` (Step 2), `S-lem:infinite-volume`
  (proof).
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace AddChar

variable {G H M E : Type*} [AddCommGroup G] [AddCommGroup H] [CommMonoid M]
  [AddCommGroup E]

open scoped Classical in
/-- **The characters above the coarse cosets `𝒪 ≠ ℤψ₀` are the characters `χ ∉ ℤψ` but those above
`ℤψ₀`**: if `ψ ∘ φ = ψ₀`, the characters `χ` with `χ ∘ φ ∉ ℤψ₀` lie outside `ℤψ`
(`compAddMonoidHom_mem_zmultiples`), so that the sum over them minus the sum over `χ ∉ ℤψ` is minus
the sum over the characters `χ ∉ ℤψ` with `χ ∘ φ ∈ ℤψ₀`. -/
theorem sum_compAddMonoidHom_not_mem_sub_sum_not_mem [Fintype (AddChar G M)] (φ : H →+ G)
    {ψ : AddChar G M} {ψ₀ : AddChar H M} (hψ : ψ.compAddMonoidHom φ = ψ₀)
    (f : AddChar G M → E) :
    ∑ χ with χ.compAddMonoidHom φ ∉ AddSubgroup.zmultiples ψ₀, f χ -
        ∑ χ with χ ∉ AddSubgroup.zmultiples ψ, f χ =
      -∑ χ with χ ∉ AddSubgroup.zmultiples ψ ∧
          χ.compAddMonoidHom φ ∈ AddSubgroup.zmultiples ψ₀, f χ := by
  have hsub : (univ.filter fun χ : AddChar G M ↦
      χ.compAddMonoidHom φ ∉ AddSubgroup.zmultiples ψ₀) ⊆
      univ.filter fun χ ↦ χ ∉ AddSubgroup.zmultiples ψ := fun χ ↦ by
    simp only [mem_filter, mem_univ, true_and]
    exact fun h hχ ↦ h (hψ ▸ compAddMonoidHom_mem_zmultiples φ ψ hχ)
  rw [← sum_sdiff hsub, sub_add_cancel_right]
  refine congrArg Neg.neg (sum_congr (Finset.ext fun χ ↦ ?_) fun _ _ ↦ rfl)
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_not]

end AddChar

namespace CoreLean.WilsonLoop

variable {E : Type*} [AddCommMonoid E]

/-- **A sum over the characters of a torus is the sum over its labels** (`planeWaveAddEquiv`). -/
theorem sum_filter_planeWave {d N : ℕ} [NeZero N] (p : AddChar (Fin d → ZMod N) ℂ → Prop)
    [DecidablePred p] (f : AddChar (Fin d → ZMod N) ℂ → E) :
    ∑ χ with p χ, f χ = ∑ s with p (planeWave s), f (planeWave s) :=
  (sum_equiv planeWaveAddEquiv.toEquiv (fun s ↦ by simp) fun _ _ ↦ rfl).symm

/-- **The momentum of a transported label** is its momentum. -/
@[simp]
theorem Site.torusMomentum_cast {n n' : ℕ} (h : n = n') (s : Site n) :
    torusMomentum (s.cast h) = torusMomentum s := by
  subst h
  rfl

/-- **The transport of the labels keeps the multiples.** -/
@[simp]
theorem Site.cast_mem_zmultiples_cast_iff {n n' : ℕ} (h : n = n') {s θ : Site n} :
    s.cast h ∈ AddSubgroup.zmultiples (θ.cast h) ↔ s ∈ AddSubgroup.zmultiples θ := by
  subst h
  rfl

open scoped Classical in
/-- **A sum over the characters `χ ∉ ℤψ_θ` along the transport of the labels**: for the transport
`θ'` of `θ` along `n = n'`, the sum over the characters `χ'` of `(ℤ/n')^4` off `ℤψ_{θ'}` is the sum
over the characters `χ` of `(ℤ/n)^4` off `ℤψ_θ`, read along the transport back. -/
theorem sum_not_mem_zmultiples_planeWave_cast {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n')
    (θ : Site n) (f : AddChar (Site n') ℂ → E) :
    ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave (θ.cast h)), f χ =
      ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave θ),
        f (χ.compAddMonoidHom (Site.castAddEquiv h.symm).toAddMonoidHom) := by
  subst h
  rfl

namespace Scales

variable (S : Scales) {i j : ℕ}

/-- **The quasi-momenta of `T^{(j)}` above the multiples of a coarse quasi-momentum lie on a lattice
of the quasi-momentum above it** (Supplement `S-prop:one-loop-window`, Step 2: the omitted points
"do not depend on `m`"): if the plane wave of `s` read along the translations of `T^{(i)}` is a
multiple of that of `θ`, then `p_s ∈ (2π/N₀)ℤ^4` for every `N₀` with `p_θ ∈ (2π/N₀)ℤ^4` and
`L^{i-j} ∣ N₀`: `p_s - k p_θ ∈ (2π/L^{i-j})ℤ^4` for some `k ∈ ℤ`
(`exists_torusMomentum_sub_zsmul_mem_torusMomenta`). -/
theorem torusMomentum_mem_torusMomenta_of_mem_zmultiples (hji : j ≤ i) (hi : i ≤ S.k)
    {s θ : Site (S.cellNum j)}
    (h : (planeWave s).compAddMonoidHom (S.cellCentreHom hji hi) ∈
      AddSubgroup.zmultiples ((planeWave θ).compAddMonoidHom (S.cellCentreHom hji hi)))
    {N₀ : ℕ} [NeZero N₀] (hN₀ : S.L ^ (i - j) ∣ N₀)
    (hθ : torusMomentum θ ∈ torusMomenta (Fin 4) N₀) :
    torusMomentum s ∈ torusMomenta (Fin 4) N₀ := by
  obtain ⟨k, hk⟩ := S.exists_torusMomentum_sub_zsmul_mem_torusMomenta hji hi h
  simpa using add_mem (torusMomenta_le_of_dvd hN₀ hk) (zsmul_mem hθ k)

variable {L : ℕ} {hL : Odd L} {h3 : 3 ≤ L} {n e : ℕ} {𝕜 V : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- **Along the chain the sides of the lattices `T^{(i)}`, as positive integers, tend to infinity**
(`tendsto_cellNum_torusChain`). -/
theorem tendsto_pnat_cellNum_torusChain (i : ℕ) :
    Tendsto (fun m ↦ (⟨(torusChain L hL h3 n e m).cellNum i, NeZero.pos _⟩ : ℕ+)) atTop atTop :=
  tendsto_atTop.2 fun b ↦ (tendsto_atTop.1 (tendsto_cellNum_torusChain i) b).mono
    fun _ hm ↦ (PNat.coe_le_coe _ _).1 hm

open scoped Classical in
/-- **The omitted fibres do not contribute to the limits along the chain** (Supplement
`S-prop:one-loop-window`, Step 2: "besides `ℤ(p₀ + l)` these sums omit a set of points which does
not depend on `m` and avoids the singular points of the integrands of the level, where these
integrands are therefore bounded"): on the tori `𝕋_m` of the chain, let `q_m` be labels of `T^{(k)}`
and `θ_m` labels of `T^{(i)}` above them (`ψ_{θ_m} ∘ L^{k-i} = ψ_{q_m}`), of one momentum `p_θ`
from the torus `𝕋_{m₀}` on.  If functions `g_m` of the labels of `T^{(i)}` are, at each momentum,
eventually bounded at the labels outside `ℤθ_m`, then `K_m^{-4}` times the sum of `g_m` over the
labels above `ℤψ_{q_m}` outside `ℤψ_{θ_m}` tends to `0`, `K_m` the side of `T^{(i)}`: their momenta
lie on the lattice of `T^{(i)}` of `𝕋_{m₀}` (`torusMomentum_mem_torusMomenta_of_mem_zmultiples`),
and such labels do not contribute (`tendsto_inv_pow_smul_sum_of_mem_torusMomenta_of_norm_le`). -/
theorem tendsto_inv_pow_smul_sum_omittedFibres_torusChain {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n + 1)
    (q : ∀ m, Site ((torusChain L hL h3 n e m).cellNum k))
    (θ : ∀ m, Site ((torusChain L hL h3 n e m).cellNum i))
    (hθq : ∀ m, (planeWave (θ m)).compAddMonoidHom
      ((torusChain L hL h3 n e m).cellCentreHom hik (hk.trans_eq torusChain_k.symm)) =
        planeWave (q m))
    {m₀ : ℕ} (hθ : ∀ᶠ m in atTop, torusMomentum (θ m) = torusMomentum (θ m₀))
    (g : ∀ m, Site ((torusChain L hL h3 n e m).cellNum i) → V)
    (hg : ∀ y, ∃ C, ∀ᶠ m in atTop, ∀ s, planeWave s ∉ AddSubgroup.zmultiples (planeWave (θ m)) →
      torusMomentum s = y → ‖g m s‖ ≤ C) :
    Tendsto (fun m ↦ ((((torusChain L hL h3 n e m).cellNum i : ℕ) : 𝕜) ^ 4)⁻¹ •
        ∑ s with planeWave s ∉ AddSubgroup.zmultiples (planeWave (θ m)) ∧
            (planeWave s).compAddMonoidHom
                ((torusChain L hL h3 n e m).cellCentreHom hik (hk.trans_eq torusChain_k.symm)) ∈
              AddSubgroup.zmultiples (planeWave (q m)),
          g m s) atTop (𝓝 0) := by
  have hK := tendsto_pnat_cellNum_torusChain (L := L) (hL := hL) (h3 := h3) (n := n) (e := e) i
  -- the side of `T^{(i)}` of `𝕋_{m₀}` is a multiple of `L^{k-i}`
  have hdvd : L ^ (k - i) ∣ (torusChain L hL h3 n e m₀).cellNum i :=
    Dvd.intro _ ((torusChain L hL h3 n e m₀).L_pow_sub_mul_cellNum hik
      (hk.trans (Nat.le_add_left _ _)))
  set D := fun m ↦ univ.filter fun s : Site ((torusChain L hL h3 n e m).cellNum i) ↦
    planeWave s ∉ AddSubgroup.zmultiples (planeWave (θ m)) ∧
      (planeWave s).compAddMonoidHom
          ((torusChain L hL h3 n e m).cellCentreHom hik (hk.trans_eq torusChain_k.symm)) ∈
        AddSubgroup.zmultiples (planeWave (q m))
  -- the omitted labels have momenta on the lattice of `T^{(i)}` of `𝕋_{m₀}`
  have hD : ∀ᶠ m in atTop, ∀ s ∈ D m,
      torusMomentum s ∈ torusMomenta (Fin 4) ((torusChain L hL h3 n e m₀).cellNum i) := by
    filter_upwards [hθ] with m hm s hs
    refine (torusChain L hL h3 n e m).torusMomentum_mem_torusMomenta_of_mem_zmultiples hik
      (hk.trans_eq torusChain_k.symm) (by rw [hθq]; exact (mem_filter.1 hs).2.2) hdvd ?_
    rw [hm]
    exact torusMomentum_mem_torusMomenta _
  have hgD (y : EuclideanSpace ℝ (Fin 4)) :
      ∃ C, ∀ᶠ m in atTop, ∀ s ∈ D m, torusMomentum s = y → ‖g m s‖ ≤ C := by
    obtain ⟨C, hC⟩ := hg y
    exact ⟨C, hC.mono fun m hm s hs ↦ hm s (mem_filter.1 hs).2.1⟩
  have h := tendsto_inv_pow_smul_sum_of_mem_torusMomenta_of_norm_le (𝕜 := 𝕜) hK _ hD g hgD
  rw [Fintype.card_fin] at h
  exact h

end Scales

end CoreLean.WilsonLoop
