module

public import CoreLean.AverageCanonical
public import CoreLean.WilsonLoop.Core.GridSymmetry
public import CoreLean.WilsonLoop.Core.AvgLoopsLtIn
public import CoreLean.WilsonLoop.Core.LogInverseGerm

@[expose] public section

/-!
# The symmetry of the average at complex configurations: `lem:average`(iv)

The average `M` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`;
`Config.blockAverage`) commutes with the symmetries of the lattice, `M(ĥW) = h M(W)` for every
symmetry `h` of the coarse lattice, `ĥ = h.scale L` (`lem:average`(iv)).  For the translations
and the permutations of the coordinates, and for the reflections `x_μ ↦ -x_μ` at the bonds in
the other directions, this holds for every configuration with values in `GL(N, ℂ)`: it is
upstream's `AverageHolo.avgG_translate`, `avgG_perm`, `avgG_refl` (`Config.blockAverage_eq_avgG`
is `rfl`).  The reflection in the direction of a bond maps it to a reversed bond, at which the
average is read through `lem:average`(i), `M(W)(c⁻¹) = M(W)(c)⁻¹`
(`AverageHolo.avgZ_neg_of_loop`).  That needs the ball `‖W - 1‖ ≤ r` and the logarithm of
`def:average` to behave under the reversal at the loops: the loops of `c⁻¹` are `k⁻¹ℓ⁻¹k`, `ℓ`
the loops of `c` and `k = W([c])`, and one asks that `k⁻¹ℓ⁻¹k` lies in the ball exactly when `ℓ`
does and that then `log(k⁻¹ℓ⁻¹k) = -Ad_k⁻¹ log ℓ` (`Average.ReversibleLoop`).

This holds at every gauge field with values in `G` (`Average.reversibleLoop_of_mem`, the case of
`AverageLatticeSymm.lean`) and at the complex configurations near a gauge field whose loops lie
strictly inside the ball (`Config.eventually_avgLoopsRevIn`: both tests pass, and the logarithm
of the inverse is the negative of the logarithm near a point of `G`,
`ContinuousAt.eventually_LogM_inv_eq_neg_of_mem`), which are the configurations `e^{iB} V` of the
derivatives of the average at `V` (`def:unit-average`).  The condition is invariant under the
symmetries (`Config.AvgLoopsWith.act`): a symmetry maps the loops of a bond to those of its image,
the reflection in the direction of the bond to those of the reversed bond, and the condition is
invariant under `(k, ℓ) ↦ (k⁻¹, k⁻¹ℓ⁻¹k)` (`Average.reversibleLoop_conj_inv_iff`).

## Main definitions

* `CoreLean.Average.ReversibleLoop r k ℓ`: the ball and the logarithm of `def:average` behave
  under the reversal at the loop `ℓ` of a bond with the straight transport `k`.
* `CoreLean.AverageHolo.LoopsWith Q V y κ L off ord`: the pairs `(V([c]), V(ℓ))` of the loops of a
  bond satisfy `Q`.
* `CoreLean.Config.AvgLoopsWith Q L W`, `CoreLean.Config.AvgLoopsRevIn r L W`: the same at every
  bond of the coarse lattice, for the paths of `def:block-paths`, and for `Q = ReversibleLoop r`.

## Main statements

* `CoreLean.WilsonLoop.LatticeSymm.act_translation`, `LatticeSymm.act_permute`,
  `LatticeSymm.act_reflection`, `LatticeSymm.act_mul`: the pull-back of the configurations is a
  right action, which on the generators is upstream's translation, permutation and reflection.
* `CoreLean.Config.AvgLoopsWith.act`: the condition is invariant under the symmetries when `Q` is
  invariant under `(k, ℓ) ↦ (k⁻¹, k⁻¹ℓ⁻¹k)`; `Config.AvgLoopsRevIn.act`, and
  `Config.AvgLoopsLtIn.act` for the gauge fields with values in `G`.
* `CoreLean.Config.blockAverage_act_scale`: **`lem:average`(iv)**, `M(ĥW) = h M(W)` for every
  configuration `W` with `Config.AvgLoopsRevIn`.
* `CoreLean.Config.avgLoopsRevIn_of_isGField`, `CoreLean.Config.eventually_avgLoopsRevIn`: the
  condition holds at the gauge fields with values in `G`, and near those whose loops lie strictly
  inside the ball.

## Implementation notes

* **The condition.**  The source's `M` is a map on the oriented bonds, and there (iv) holds for
  every complex configuration: its proof maps the loops of `c` to those of `θc` (upstream's
  `AverageHolo.avgG_translate`, `avgG_perm`, `avgG_refl`, for every `L ∈ ℤ`).  `Config.blockAverage`
  stores the positive bonds only and reads a negative bond as the inverse of its reversal, so for
  it (iv) for every `h` is equivalent to (i) at `W`, `M(W)(c⁻¹) = M(W)(c)⁻¹`.
  `Average.ReversibleLoop` (`Config.AvgLoopsRevIn`) is a sufficient condition for (i), open
  (`Config.eventually_avgLoopsRevIn`) and invariant under the symmetries.
* **The gauge fields.**  `blockAverage_pullback` (`AverageLatticeSymm.lean`) is the case of the
  gauge fields with values in `G` (`avgLoopsRevIn_of_isGField`).

## References

* Core `def:average`, `lem:average`(i), (iv) and their proofs, `lem:average-domain`(ii),
  `def:unit-average`; [WL], the paragraph before `cor:symmetries`.
-/

open Matrix Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The reversal at one loop -/

namespace Average

variable {r : ℝ} {k ℓ : (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The ball and the logarithm of `def:average` behave under the reversal at a loop** (Core
`lem:average`(i)): for the straight transport `k = W([c])` of a bond `c` and the transport `ℓ` of
a loop of `c`, the matrix `k⁻¹ℓ⁻¹k`, the transport of the corresponding loop of the reversed bond
`c⁻¹` (`AverageHolo.hol_lpathZ_neg`), lies in the ball `‖W - 1‖ ≤ r` exactly when `ℓ` does, and
then `log(k⁻¹ℓ⁻¹k) = -Ad_k⁻¹ log ℓ`.  These are the hypotheses of `AverageHolo.avgZ_neg_of_loop`
at one loop; they hold at the gauge fields with values in `G` (`reversibleLoop_of_mem`) and where
`ℓ` and `k⁻¹ℓ⁻¹k` lie strictly inside the ball and `log ℓ⁻¹ = -log ℓ` (`reversibleLoop_of_lt`). -/
structure ReversibleLoop (r : ℝ) (k ℓ : GLN) : Prop where
  /-- The loop of the reversed bond lies in the ball exactly when the loop does. -/
  inBall_conj_inv_iff : InBall r (k⁻¹ * ℓ⁻¹ * k) ↔ InBall r ℓ
  /-- In the ball, the logarithm of the loop of the reversed bond is `-Ad_k⁻¹ log ℓ`. -/
  logU_conj_inv : InBall r ℓ → logU (k⁻¹ * ℓ⁻¹ * k) = -Ad k⁻¹ (logU ℓ)

private theorem conj_inv_conj_inv (k ℓ : GLN) : k⁻¹⁻¹ * (k⁻¹ * ℓ⁻¹ * k)⁻¹ * k⁻¹ = ℓ := by
  group

/-- The condition at the loop of the reversed bond: the reversed bond has the straight transport
`k⁻¹` and the loop `k⁻¹ℓ⁻¹k`, whose own reversal is `ℓ`. -/
theorem ReversibleLoop.conj_inv (h : ReversibleLoop r k ℓ) :
    ReversibleLoop r k⁻¹ (k⁻¹ * ℓ⁻¹ * k) where
  inBall_conj_inv_iff := by rw [conj_inv_conj_inv]; exact h.inBall_conj_inv_iff.symm
  logU_conj_inv h' := by
    rw [conj_inv_conj_inv, inv_inv, h.logU_conj_inv (h.inBall_conj_inv_iff.1 h'), Ad_neg,
      neg_neg, ← Ad_mul, mul_inv_cancel, Ad_one]

/-- **A condition on the pairs (straight transport, loop) which passes to the reversed bond is
invariant under the reversal**: the reversal `(k, ℓ) ↦ (k⁻¹, k⁻¹ℓ⁻¹k)` is an involution. -/
theorem conj_inv_iff_of_imp {Q : GLN → GLN → Prop}
    (hQ : ∀ k ℓ, Q k ℓ → Q k⁻¹ (k⁻¹ * ℓ⁻¹ * k)) (k ℓ : GLN) :
    Q k⁻¹ (k⁻¹ * ℓ⁻¹ * k) ↔ Q k ℓ := by
  refine ⟨fun h ↦ ?_, hQ k ℓ⟩
  have := hQ _ _ h
  rwa [conj_inv_conj_inv, inv_inv] at this

/-- **The condition is invariant under the reversal of the bond**, `(k, ℓ) ↦ (k⁻¹, k⁻¹ℓ⁻¹k)`. -/
theorem reversibleLoop_conj_inv_iff :
    ReversibleLoop r k⁻¹ (k⁻¹ * ℓ⁻¹ * k) ↔ ReversibleLoop r k ℓ :=
  conj_inv_iff_of_imp (fun _ _ ↦ ReversibleLoop.conj_inv) k ℓ

/-- **Strictly inside the ball**: if `ℓ` and `k⁻¹ℓ⁻¹k` lie strictly inside the ball and
`log ℓ⁻¹ = -log ℓ`, the ball and the logarithm behave under the reversal at `ℓ`
(`logU_conj`). -/
theorem reversibleLoop_of_lt (h₁ : ‖(ℓ : Mat) - 1‖ < r)
    (h₂ : ‖((k⁻¹ * ℓ⁻¹ * k : GLN) : Mat) - 1‖ < r) (h₃ : logU ℓ⁻¹ = -logU ℓ) :
    ReversibleLoop r k ℓ where
  inBall_conj_inv_iff := iff_of_true h₂.le h₁.le
  logU_conj_inv _ := by
    have := logU_conj k⁻¹ ℓ⁻¹
    rw [inv_inv] at this
    rw [this, h₃, Ad_neg]

/-- **At a gauge field** (Core `lem:average`(i)): for `k`, `ℓ` in `G` the ball is invariant under
`ℓ ↦ k⁻¹ℓ⁻¹k` (`inBall_conj_of_mem`, `inBall_inv`) and `log ℓ⁻¹ = -log ℓ` in the ball of radius
`r_G` (`logU_inv_of_mem`). -/
theorem reversibleLoop_of_mem {G : GaugeGroup N} (hr : G.IsLogRadius r) (hk : k ∈ G.carrier)
    (hℓ : ℓ ∈ G.carrier) : ReversibleLoop r k ℓ where
  inBall_conj_inv_iff := by
    have := inBall_conj_of_mem (r := r) _ (G.carrier.inv_mem hk) ℓ⁻¹
    rw [inv_inv] at this
    exact this.trans (inBall_inv (G.unitary _ hℓ) r)
  logU_conj_inv hb := by
    have := logU_conj k⁻¹ ℓ⁻¹
    rw [inv_inv] at this
    rw [this, logU_inv_of_mem hr hℓ hb, Ad_neg]

/-- For `k`, `ℓ` in `G`, the loop `k⁻¹ℓ⁻¹k` of the reversed bond has the distance of `ℓ` to `1`
(Core, the proof of `lem:average`(i); `k`, `ℓ` are unitary). -/
theorem norm_conj_inv_sub_one_of_mem {G : GaugeGroup N} (hk : k ∈ G.carrier)
    (hℓ : ℓ ∈ G.carrier) : ‖((k⁻¹ * ℓ⁻¹ * k : GLN) : Mat) - 1‖ = ‖(ℓ : Mat) - 1‖ := by
  have e := LatticePaths.norm_conj_sub_one' (h := ℓ⁻¹) (G.unitary _ (G.carrier.inv_mem hk))
  rwa [inv_inv, LatticePaths.norm_inv_sub_one' (G.unitary _ hℓ)] at e

/-- **The condition is open near a gauge field whose loop lies strictly inside the ball**: along
families `k`, `ℓ` of invertible matrices continuous at `p₀`, with values in `G` at `p₀` and
`‖ℓ(p₀) - 1‖ < r_G`, the condition holds near `p₀`.  At `p₀` the loop of the reversed bond has
the same distance to `1` (`k`, `ℓ` unitary); near `p₀` both lie strictly inside the ball, and
`log ℓ⁻¹ = -log ℓ` (`ContinuousAt.eventually_LogM_inv_eq_neg_of_mem`). -/
theorem _root_.ContinuousAt.eventually_reversibleLoop {X : Type*} [TopologicalSpace X]
    {G : GaugeGroup N} (hr : G.IsLogRadius r) {k ℓ : X → GLN} {p₀ : X}
    (hk : ContinuousAt (fun p ↦ (k p : Mat)) p₀) (hℓ : ContinuousAt (fun p ↦ (ℓ p : Mat)) p₀)
    (hk₀ : k p₀ ∈ G.carrier) (hℓ₀ : ℓ p₀ ∈ G.carrier) (hlt : ‖(ℓ p₀ : Mat) - 1‖ < r) :
    ∀ᶠ p in 𝓝 p₀, ReversibleLoop r (k p) (ℓ p) := by
  have hc : ContinuousAt (fun p ↦ (((k p)⁻¹ * (ℓ p)⁻¹ * k p : GLN) : Mat)) p₀ := by
    simp only [Units.val_mul]
    exact (hk.coe_units_inv.mul hℓ.coe_units_inv).mul hk
  have hc₀ : ‖(((k p₀)⁻¹ * (ℓ p₀)⁻¹ * k p₀ : GLN) : Mat) - 1‖ < r := by
    rwa [norm_conj_inv_sub_one_of_mem hk₀ hℓ₀]
  filter_upwards [(hℓ.sub continuousAt_const).norm.eventually_lt continuousAt_const hlt,
    (hc.sub continuousAt_const).norm.eventually_lt continuousAt_const hc₀,
    hℓ.eventually_LogM_inv_eq_neg_of_mem hr hℓ₀ hlt.le] with p h₁ h₂ h₃
  exact reversibleLoop_of_lt h₁ h₂ h₃

end Average

/-! ### The loops of a bond -/

namespace AverageHolo

open LatticePaths BlockPaths

variable {n : ℕ} {ι : Type*} {P : ι → Type*}

/-- **The pairs `(V([c]), V(ℓ))` of the loops of a bond satisfy `Q`**: for the bond
`c = (y, y + Le_κ)`, `L ∈ ℤ`, its straight transport `k = V([c])` and the transports
`ℓ = V(ℓ_c(x, Γ, Γ'))` of its loops (`lpathZ`), `Q k ℓ`. -/
def LoopsWith (Q : GLN → GLN → Prop) (V : Config N n) (y : Site n) (κ : Fin 4) (L : ℤ)
    (off : ι → Fin 4 → ℤ) (ord : ∀ x, P x → List (Fin 4)) : Prop :=
  ∀ x Γ Γ', Q (V.hol (segZ κ y L)) (V.hol (lpathZ y κ L off ord x Γ Γ'))

variable [NeZero n] {Q : (Matrix (Fin N) (Fin N) ℂ)ˣ → (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}

/-- **`lem:average`(i) from the reversal at the loops**: where the ball and the logarithm behave
under the reversal at the loops of `c` (`Average.ReversibleLoop`), the average at the bond
`(y + Le_κ, y)` of length `-L` is the inverse of the average at `(y, y + Le_κ)`
(`avgZ_neg_of_loop`). -/
theorem avgZ_neg_of_loopsWith [Fintype ι] [∀ x, Fintype (P x)] {r : ℝ} {V : Config N n}
    {y : Site n} {κ : Fin 4} {L : ℤ} {off : ι → Fin 4 → ℤ} {ord : ∀ x, P x → List (Fin 4)}
    (h : LoopsWith (Average.ReversibleLoop r) V y κ L off ord) :
    avgZ (Average.InBall r) Average.logU V (ofs y (Pi.single κ L)) κ (-L) off ord =
      (avgZ (Average.InBall r) Average.logU V y κ L off ord)⁻¹ :=
  avgZ_neg_of_loop V y κ L off ord (fun x Γ Γ' ↦ (h x Γ Γ').inBall_conj_inv_iff)
    fun x Γ Γ' ↦ (h x Γ Γ').logU_conj_inv

/-- **The loops of the reversed bond**: the reversed bond `(y + Le_κ, y)` has the straight
transport `k⁻¹` and the loops `k⁻¹ℓ⁻¹k` (`hol_lpathZ_neg`), so a condition invariant under
`(k, ℓ) ↦ (k⁻¹, k⁻¹ℓ⁻¹k)` holds at its loops exactly when it holds at those of `c`. -/
theorem loopsWith_neg_iff [Finite ι] [∀ x, Finite (P x)]
    (hQ : ∀ k ℓ : GLN, Q k⁻¹ (k⁻¹ * ℓ⁻¹ * k) ↔ Q k ℓ) (V : Config N n)
    (y : Site n) (κ : Fin 4) (L : ℤ) (off : ι → Fin 4 → ℤ) (ord : ∀ x, P x → List (Fin 4)) :
    LoopsWith Q V (ofs y (Pi.single κ L)) κ (-L) off ord ↔ LoopsWith Q V y κ L off ord := by
  have := Fintype.ofFinite ι
  have := fun x ↦ Fintype.ofFinite (P x)
  have hk : V.hol (segZ κ (ofs y (Pi.single κ L)) (-L)) = (V.hol (segZ κ y L))⁻¹ := by
    rw [ofs_single, hol_segZ_neg]
  simp only [LoopsWith, hk, hol_lpathZ_neg, hQ]
  exact ⟨fun h x Γ Γ' ↦ h x Γ' Γ, fun h x Γ Γ' ↦ h x Γ' Γ⟩

/-- The pairs of the loops of the translated bond of the translated configuration are those of
the bond. -/
theorem loopsWith_translate [Finite ι] [∀ x, Finite (P x)] (Q : GLN → GLN → Prop)
    (V : Config N n) (t y : Site n) (κ : Fin 4) (L : ℤ) (off : ι → Fin 4 → ℤ)
    (ord : ∀ x, P x → List (Fin 4)) :
    LoopsWith Q (StraightExtension.translate V t) (y + t) κ L off ord ↔
      LoopsWith Q V y κ L off ord := by
  have := Fintype.ofFinite ι
  have := fun x ↦ Fintype.ofFinite (P x)
  have hp := pieces_translate V t y κ L off ord
  simp only [LoopsWith, hp.2.2.2, hol_lpathZ_of_pieces hp]

/-- For the family `𝐆`, the pairs of the loops of the permuted bond of the permuted configuration
are those of the bond (`loopsG_perm`). -/
theorem loopsWith_perm_G (Q : GLN → GLN → Prop) (σ : Equiv.Perm (Fin 4)) (V : Config N n)
    (y : Site n) (κ : Fin 4) (h : ℕ) (L : ℤ) :
    LoopsWith Q (permC σ V) (permSite σ y) (σ κ) L (offP h) (ordG h) ↔
      LoopsWith Q V y κ L (offP h) (ordG h) := by
  unfold LoopsWith
  rw [(pieces_perm σ V y κ L (offP h) (ordG h)).2.2.2]
  exact loopsG_perm _ σ V y κ h L

/-- For the family `𝐆`, the pairs of the loops of the reflected bond of the reflected
configuration are those of the bond (`loopsG_refl`); the reflected bond has length `-L` if
`κ = μ`. -/
theorem loopsWith_refl_G (Q : GLN → GLN → Prop) (μ : Fin 4) (V : Config N n) (y : Site n)
    (κ : Fin 4) (h : ℕ) (L : ℤ) :
    LoopsWith Q (reflC μ V) (reflSite μ y) κ (if κ = μ then -L else L) (offP h) (ordG h) ↔
      LoopsWith Q V y κ L (offP h) (ordG h) := by
  unfold LoopsWith
  rw [(pieces_refl μ V y κ L (offP h) (ordG h)).2.2.2]
  exact loopsG_refl _ μ V y κ h L

end AverageHolo

/-! ### The symmetries of the lattice on the configurations -/

namespace WilsonLoop

namespace LatticeSymm

variable {n : ℕ}

/-- The permutation of the coordinates acts on the sites by upstream's `AverageHolo.permSite`. -/
theorem site_permute (σ : Equiv.Perm (Fin 4)) :
    (permute σ : LatticeSymm n).site = AverageHolo.permSite σ := by
  funext x ν
  simp [site, eps, AverageHolo.permSite, permute, signedPerm_perm, signedPerm_sign]

/-- The reflection `x_μ ↦ -x_μ` acts on the sites by upstream's `AverageHolo.reflSite`. -/
theorem site_reflection (μ : Fin 4) :
    (reflection μ 0 : LatticeSymm n).site = AverageHolo.reflSite μ := by
  funext x ν
  simp only [reflection_zero_eq_signedPerm]
  by_cases hν : ν = μ <;> simp [site, eps, AverageHolo.reflSite, hν, Equiv.Perm.one_def]

/-- The permutation of the coordinates acts on the bonds by upstream's `AverageHolo.permB`. -/
theorem bond_permute (σ : Equiv.Perm (Fin 4)) :
    (permute σ : LatticeSymm n).bond = AverageHolo.permB σ := by
  funext b
  obtain ⟨x, μ, s⟩ := b
  simp only [permute, bond, AverageHolo.permB, signedPerm_perm, signedPerm_sign, Bond.mk.injEq,
    true_and]
  exact ⟨congrFun (site_permute σ) x, by cases s <;> rfl⟩

/-- The reflection `x_μ ↦ -x_μ` acts on the bonds by upstream's `AverageHolo.reflB`. -/
theorem bond_reflection (μ : Fin 4) :
    (reflection μ 0 : LatticeSymm n).bond = AverageHolo.reflB μ := by
  funext b
  simp only [reflection_zero_eq_signedPerm, bond, AverageHolo.reflB, signedPerm_perm,
    signedPerm_sign, Bond.mk.injEq]
  refine ⟨?_, rfl, ?_⟩
  · simpa only [reflection_zero_eq_signedPerm] using congrFun (site_reflection μ) b.site
  · by_cases hb : b.dir = μ <;> cases b.pos <;> simp [hb]

/-- The pull-back along the translation by `t` is upstream's translation by `-t`. -/
theorem act_translation (t : Site n) (U : Config N n) :
    AverageHolo.act (translation t).bond U = StraightExtension.translate U (-t) := by
  funext μ x
  simp [AverageHolo.act, StraightExtension.translate, Config.val]

/-- The pull-back along the permutation `σ` is upstream's push-forward along `σ⁻¹`. -/
theorem act_permute (σ : Equiv.Perm (Fin 4)) (U : Config N n) :
    AverageHolo.act (permute σ : LatticeSymm n).bond U = AverageHolo.permC σ⁻¹ U := by
  rw [bond_permute]
  rfl

/-- The pull-back along the reflection is upstream's reflection. -/
theorem act_reflection (μ : Fin 4) (U : Config N n) :
    AverageHolo.act (reflection μ 0 : LatticeSymm n).bond U = AverageHolo.reflC μ U := by
  rw [bond_reflection]
  rfl

/-- The pull-back along the identity is the identity. -/
@[simp]
theorem act_one (U : Config N n) : AverageHolo.act (1 : LatticeSymm n).bond U = U := by
  funext μ x
  simp [AverageHolo.act, Config.val]

variable [NeZero n]

/-- **The pull-back of the configurations is a right action**: `(hk)U = k(hU)`
(`LatticeSymm.pullback_mul` for the gauge fields). -/
theorem act_mul (h k : LatticeSymm n) (U : Config N n) :
    AverageHolo.act (h * k).bond U = AverageHolo.act k.bond (AverageHolo.act h.bond U) := by
  funext μ x
  simp only [AverageHolo.act, mul_bond, AverageHolo.act_val h.bond_rev]

end LatticeSymm

/-- The reflection `x_μ ↦ -x_μ` commutes with the inclusion `y ↦ L y` of the coarse lattice. -/
theorem reflSite_scaleSite {n L : ℕ} [NeZero n] (μ : Fin 4) (x : Site n) :
    AverageHolo.reflSite μ (scaleSite L x) = scaleSite L (AverageHolo.reflSite μ x) := by
  simpa only [LatticeSymm.scale_reflection_zero, LatticeSymm.site_reflection] using
    (LatticeSymm.reflection μ 0).scale_site_scaleSite L x

/-- The inclusion of the coarse lattice in the fine one commutes with the permutations of the
coordinates. -/
theorem permSite_scaleSite {n L : ℕ} [NeZero n] (σ : Equiv.Perm (Fin 4)) (x : Site n) :
    AverageHolo.permSite σ (scaleSite L x) = scaleSite L (AverageHolo.permSite σ x) := by
  simpa only [LatticeSymm.scale_permute, LatticeSymm.site_permute] using
    (LatticeSymm.permute σ).scale_site_scaleSite L x

/-- The reflection `x_μ ↦ -x_μ` maps the first end of the bond `(R y - e_μ, R y)` of the coarse
lattice, read in the fine lattice, to the second end `L y + L e_μ` of the bond from `L y`. -/
theorem reflSite_scaleSite_sub_unit {n L : ℕ} [NeZero n] [NeZero (L * n)] (μ : Fin 4) (y : Site n) :
    AverageHolo.reflSite μ (scaleSite L (AverageHolo.reflSite μ y - unit n μ)) =
      LatticePaths.ofs (scaleSite L y) (Pi.single μ (L : ℤ)) := by
  have hu : AverageHolo.reflSite μ (unit n μ) = -unit n μ := by simp [AverageHolo.reflSite_unit]
  rw [reflSite_scaleSite, AverageHolo.reflSite_sub, AverageHolo.reflSite_reflSite, hu,
    sub_neg_eq_add, scaleSite_add, scaleSite_unit, ← natCast_zsmul, ← AverageHolo.ofs_single]

end WilsonLoop

/-! ### The condition at every bond, and its invariance -/

namespace Config

open AverageHolo LatticePaths BlockPaths WilsonLoop

variable {n : ℕ} {L : ℕ} {r : ℝ}
  {Q : (Matrix (Fin N) (Fin N) ℂ)ˣ → (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}

/-- **The pairs of the loops of every bond of the coarse lattice satisfy `Q`**: for every bond `c`
of the coarse lattice, with the fine straight path `[c]` from `L y` and the loops of
`def:block-paths` (`Config.AvgLoopsAt`), `Q (W([c])) (W(ℓ))` for every loop `ℓ` of `c`
(`AverageHolo.LoopsWith`). -/
def AvgLoopsWith (Q : GLN → GLN → Prop) (L : ℕ) [NeZero (L * n)] (W : Config N (L * n)) : Prop :=
  ∀ (μ : Fin 4) (y : Site n),
    LoopsWith Q W (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2))

/-- **The ball and the logarithm of `def:average` behave under the reversal at the loops of every
bond** (Core `lem:average`(i)): `Config.AvgLoopsWith` for `Average.ReversibleLoop r`.  At such a
configuration the average commutes with the symmetries of the lattice
(`Config.blockAverage_act_scale`, `lem:average`(iv)). -/
def AvgLoopsRevIn (r : ℝ) (L : ℕ) [NeZero (L * n)] (W : Config N (L * n)) : Prop :=
  W.AvgLoopsWith (Average.ReversibleLoop r) L

/-- At a gauge field with values in `G` the ball and the logarithm behave under the reversal at
every loop (`Average.reversibleLoop_of_mem`). -/
theorem avgLoopsRevIn_of_isGField [NeZero (L * n)] {G : GaugeGroup N} (hr : G.IsLogRadius r)
    {W : Config N (L * n)} (hW : LatticeKappa.IsGField G W) : W.AvgLoopsRevIn r L :=
  fun _ _ _ _ _ ↦ Average.reversibleLoop_of_mem hr (hW.hol_mem _) (hW.hol_mem _)

/-- **Near a gauge field whose loops lie strictly inside the ball, the ball and the logarithm
behave under the reversal at every loop**: along a family of configurations whose values on the
positive bonds are continuous at `p₀`, with values in `G` at `p₀` and `Config.AvgLoopsLtIn` there
(`ContinuousAt.eventually_reversibleLoop`).  The configurations `e^{iB} V`, `B` near `0`, of the
derivatives of the average at `V` (`def:unit-average`) are such a family. -/
theorem eventually_avgLoopsRevIn [NeZero n] [NeZero (L * n)] {G : GaugeGroup N}
    (hr : G.IsLogRadius r) {X : Type*} [TopologicalSpace X] {W : X → Config N (L * n)} {p₀ : X}
    (hW : ∀ σ w, ContinuousAt (fun p ↦ ((W p σ w : GLN) : Mat)) p₀)
    (hG : LatticeKappa.IsGField G (W p₀)) (hl : (W p₀).AvgLoopsLtIn r L) :
    ∀ᶠ p in 𝓝 p₀, (W p).AvgLoopsRevIn r L :=
  eventually_all.2 fun μ ↦ eventually_all.2 fun y ↦ eventually_all.2 fun x ↦
    eventually_all.2 fun Γ ↦ eventually_all.2 fun Γ' ↦
      (continuousAt_hol hW _).eventually_reversibleLoop hr (continuousAt_hol hW _)
        (hG.hol_mem _) (hG.hol_mem _) (hl μ y x Γ Γ')

variable [NeZero n] [NeZero (L * n)]

/-- The pairs of the loops of the bond from `y` of the translated configuration are those of the
bond from `y + t`. -/
theorem loopsWith_act_translation (Q : GLN → GLN → Prop) (W : Config N (L * n)) (t : Site n)
    (μ : Fin 4) (y : Site n) :
    LoopsWith Q (act ((LatticeSymm.translation t).scale L).bond W) (scaleSite L y) μ (L : ℤ)
        (offP (L / 2)) (ordG (L / 2)) ↔
      LoopsWith Q W (scaleSite L (y + t)) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) := by
  rw [LatticeSymm.scale_translation, LatticeSymm.act_translation]
  have e : scaleSite L y = scaleSite L (y + t) + -scaleSite L t := by
    rw [scaleSite_add, add_neg_cancel_right]
  rw [e]
  exact loopsWith_translate Q W _ _ μ _ _ _

/-- The pairs of the loops of the bond `(y, μ)` of the permuted configuration are those of the
bond `(σ y, σ μ)`. -/
theorem loopsWith_act_permute (Q : GLN → GLN → Prop) (W : Config N (L * n))
    (σ : Equiv.Perm (Fin 4)) (μ : Fin 4) (y : Site n) :
    LoopsWith Q (act ((LatticeSymm.permute σ : LatticeSymm n).scale L).bond W) (scaleSite L y) μ
        (L : ℤ) (offP (L / 2)) (ordG (L / 2)) ↔
      LoopsWith Q W (scaleSite L (permSite σ y)) (σ μ) (L : ℤ) (offP (L / 2)) (ordG (L / 2)) := by
  rw [LatticeSymm.scale_permute, LatticeSymm.act_permute]
  have e : scaleSite L y = permSite σ⁻¹ (scaleSite L (permSite σ y)) := by
    rw [← permSite_scaleSite, Equiv.Perm.inv_def, permSite_symm]
  have e' : μ = σ⁻¹ (σ μ) := by simp
  conv_lhs => rw [e, e']
  exact loopsWith_perm_G Q σ⁻¹ W _ _ _ _

/-- The pairs of the loops of the bond `(y, μ)` of the reflected configuration, `μ ≠ μ₀`, are
those of the bond `(R y, μ)`. -/
theorem loopsWith_act_reflection_of_ne (Q : GLN → GLN → Prop) (W : Config N (L * n))
    {μ₀ μ : Fin 4} (hμ : μ ≠ μ₀) (y : Site n) :
    LoopsWith Q (act ((LatticeSymm.reflection μ₀ 0 : LatticeSymm n).scale L).bond W)
        (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) ↔
      LoopsWith Q W (scaleSite L (reflSite μ₀ y)) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) := by
  have h := loopsWith_refl_G Q μ₀ W (scaleSite L (reflSite μ₀ y)) μ (L / 2) L
  simp only [hμ, ↓reduceIte, reflSite_scaleSite, reflSite_reflSite] at h
  rwa [LatticeSymm.scale_reflection_zero, LatticeSymm.act_reflection]

/-- The pairs of the loops of the bond `(y, μ₀)` of the configuration reflected in the direction
`μ₀` are, for a condition invariant under the reversal of the bonds, those of the bond
`(R y - e_μ₀, μ₀)`: the reflection maps that bond to the reversal of the bond `(y, μ₀)`
(`loopsWith_neg_iff`). -/
theorem loopsWith_act_reflection_self (hQ : ∀ k ℓ : GLN, Q k⁻¹ (k⁻¹ * ℓ⁻¹ * k) ↔ Q k ℓ)
    (W : Config N (L * n)) (μ : Fin 4) (y : Site n) :
    LoopsWith Q (act ((LatticeSymm.reflection μ 0 : LatticeSymm n).scale L).bond W)
        (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) ↔
      LoopsWith Q W (scaleSite L (reflSite μ y - unit n μ)) μ (L : ℤ) (offP (L / 2))
        (ordG (L / 2)) := by
  have h := loopsWith_refl_G Q μ W (scaleSite L (reflSite μ y - unit n μ)) μ (L / 2) L
  simp only [↓reduceIte, reflSite_scaleSite_sub_unit] at h
  rw [LatticeSymm.scale_reflection_zero, LatticeSymm.act_reflection, ← h]
  exact (loopsWith_neg_iff hQ _ _ _ _ _ _).symm

/-- **The condition is invariant under the symmetries of the lattice** when `Q` is invariant
under the reversal of the bonds, `(k, ℓ) ↦ (k⁻¹, k⁻¹ℓ⁻¹k)`: a symmetry maps the loops of a bond
to those of its image, and the reflection in the direction of the bond to those of the reversed
bond (Core, the proofs of `lem:average`(i) and (iv)).  By `LatticeSymm.induction_on`. -/
theorem AvgLoopsWith.act (hQ : ∀ k ℓ : GLN, Q k⁻¹ (k⁻¹ * ℓ⁻¹ * k) ↔ Q k ℓ)
    {W : Config N (L * n)} (hW : W.AvgLoopsWith Q L) (h : LatticeSymm n) :
    (act (h.scale L).bond W).AvgLoopsWith Q L := by
  induction h using LatticeSymm.induction_on generalizing W with
  | one => rwa [LatticeSymm.scale_one, LatticeSymm.act_one]
  | mul a b ha hb => rw [LatticeSymm.scale_mul, LatticeSymm.act_mul]; exact hb (ha hW)
  | translation t => exact fun μ y ↦ (loopsWith_act_translation Q W t μ y).2 (hW _ _)
  | permute σ => exact fun μ y ↦ (loopsWith_act_permute Q W σ μ y).2 (hW _ _)
  | reflection μ₀ =>
    intro μ y
    by_cases hμ : μ = μ₀
    · subst hμ
      exact (loopsWith_act_reflection_self hQ W μ y).2 (hW _ _)
    · exact (loopsWith_act_reflection_of_ne Q W hμ y).2 (hW _ _)

/-- **The reversal condition is invariant under the symmetries of the lattice**
(`AvgLoopsWith.act`, `Average.reversibleLoop_conj_inv_iff`). -/
theorem AvgLoopsRevIn.act {W : Config N (L * n)} (hW : W.AvgLoopsRevIn r L) (h : LatticeSymm n) :
    (act (h.scale L).bond W).AvgLoopsRevIn r L :=
  AvgLoopsWith.act (fun _ _ ↦ Average.reversibleLoop_conj_inv_iff) hW h

/-- **The loops of the gauge fields lying strictly inside the ball are invariant under the
symmetries of the lattice**: for a gauge field `V` with values in `G` whose loops lie strictly
inside the ball (`Config.AvgLoopsLtIn`), so do those of `ĥV` (`AvgLoopsWith.act`; the conjugate
`k⁻¹ℓ⁻¹k` of the inverse of a unitary `ℓ` by a unitary `k` has the distance of `ℓ` to `1`). -/
theorem AvgLoopsLtIn.act {G : GaugeGroup N} {V : Config N (L * n)}
    (hV : LatticeKappa.IsGField G V) (hl : V.AvgLoopsLtIn r L) (h : LatticeSymm n) :
    (act (h.scale L).bond V).AvgLoopsLtIn r L := by
  have hQ : ∀ k ℓ : GLN, k ∈ G.carrier ∧ ℓ ∈ G.carrier ∧ ‖(ℓ : Mat) - 1‖ < r →
      k⁻¹ ∈ G.carrier ∧ k⁻¹ * ℓ⁻¹ * k ∈ G.carrier ∧ ‖((k⁻¹ * ℓ⁻¹ * k : GLN) : Mat) - 1‖ < r := by
    rintro k ℓ ⟨hk, hℓ, hlt⟩
    refine ⟨G.carrier.inv_mem hk, G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem hk)
      (G.carrier.inv_mem hℓ)) hk, ?_⟩
    rwa [Average.norm_conj_inv_sub_one_of_mem hk hℓ]
  have hW : V.AvgLoopsWith (fun k ℓ ↦ k ∈ G.carrier ∧ ℓ ∈ G.carrier ∧ ‖(ℓ : Mat) - 1‖ < r) L :=
    fun μ y x Γ Γ' ↦ ⟨hV.hol_mem _, hV.hol_mem _, hl μ y x Γ Γ'⟩
  exact fun μ y x Γ Γ' ↦ (AvgLoopsWith.act (Average.conj_inv_iff_of_imp hQ) hW h μ y x Γ Γ').2.2

/-! ### `lem:average`(iv) -/

/-- `lem:average`(iv) for the translations, at every configuration. -/
theorem blockAverage_act_translation (W : Config N (L * n)) (t : Site n) :
    (act ((LatticeSymm.translation t).scale L).bond W).blockAverage r L =
      act (LatticeSymm.translation t).bond (W.blockAverage r L) := by
  funext μ y
  change avgG _ _ _ (scaleSite L y) μ (L / 2) L =
    (W.blockAverage r L).val ((LatticeSymm.translation t).bond ⟨y, μ, true⟩)
  rw [LatticeSymm.scale_translation, LatticeSymm.act_translation, LatticeSymm.bond_translation]
  have e : scaleSite L y = scaleSite L (y + t) + -scaleSite L t := by
    rw [scaleSite_add, add_neg_cancel_right]
  rw [e, avgG_translate]
  rfl

/-- `lem:average`(iv) for the permutations of the coordinates, at every configuration. -/
theorem blockAverage_act_permute (W : Config N (L * n)) (σ : Equiv.Perm (Fin 4)) :
    (act ((LatticeSymm.permute σ : LatticeSymm n).scale L).bond W).blockAverage r L =
      act (LatticeSymm.permute σ).bond (W.blockAverage r L) := by
  funext μ y
  change avgG _ _ _ (scaleSite L y) μ (L / 2) L =
    (W.blockAverage r L).val ((LatticeSymm.permute σ).bond ⟨y, μ, true⟩)
  rw [LatticeSymm.scale_permute, LatticeSymm.act_permute, LatticeSymm.bond_permute]
  have e : scaleSite L y = permSite σ⁻¹ (scaleSite L (permSite σ y)) := by
    rw [← permSite_scaleSite, Equiv.Perm.inv_def, permSite_symm]
  have e' : μ = σ⁻¹ (σ μ) := by simp
  conv_lhs => rw [e, e']
  rw [avgG_perm]
  rfl

/-- `lem:average`(iv) for the reflections `x_μ ↦ -x_μ`, at every configuration at which the ball
and the logarithm behave under the reversal at the loops of the bonds in the direction `μ` of the
reflected configuration: there the reflected bond is reversed, and the average at it is the
inverse of the average at the positive bond (`avgZ_neg_of_loopsWith`, `lem:average`(i)). -/
theorem blockAverage_act_reflection {W : Config N (L * n)} (μ₀ : Fin 4)
    (hW : (act ((LatticeSymm.reflection μ₀ 0 : LatticeSymm n).scale L).bond W).AvgLoopsRevIn r L) :
    (act ((LatticeSymm.reflection μ₀ 0 : LatticeSymm n).scale L).bond W).blockAverage r L =
      act (LatticeSymm.reflection μ₀ 0).bond (W.blockAverage r L) := by
  funext μ y
  have hμy := hW μ y
  rw [LatticeSymm.scale_reflection_zero, LatticeSymm.act_reflection] at hμy ⊢
  change avgG _ _ _ (scaleSite L y) μ (L / 2) L =
    (W.blockAverage r L).val ((LatticeSymm.reflection μ₀ 0).bond ⟨y, μ, true⟩)
  rw [LatticeSymm.bond_reflection]
  by_cases hμ : μ = μ₀
  · subst hμ
    -- the reflected bond is reversed: `M` there is the inverse of `M` at the positive bond
    have h1 := avgG_refl (Average.InBall r) Average.logU μ W
      (scaleSite L (reflSite μ y - unit n μ)) μ (L / 2) L
    simp only [↓reduceIte, reflSite_scaleSite_sub_unit] at h1
    rw [avgG, avgZ_neg_of_loopsWith hμy] at h1
    rw [show reflB μ ⟨y, μ, true⟩ = ⟨reflSite μ y, μ, false⟩ by simp [reflB],
      ← inv_inv (avgG _ _ _ _ _ _ _)]
    exact congrArg (·⁻¹) h1
  · have h1 := avgG_refl (Average.InBall r) Average.logU μ₀ W
      (scaleSite L (reflSite μ₀ y)) μ (L / 2) L
    simp only [hμ, ↓reduceIte, reflSite_scaleSite, reflSite_reflSite] at h1
    rw [show reflB μ₀ ⟨y, μ, true⟩ = ⟨reflSite μ₀ y, μ, true⟩ by simp [reflB, hμ]]
    exact h1

/-- **`lem:average`(iv) at complex configurations**: the average commutes with the symmetries of
the lattice, `M(ĥW) = h M(W)` for every symmetry `h` of the coarse lattice, `ĥ = h.scale L` the
same symmetry of the fine lattice, and every configuration `W` with values in `GL(N, ℂ)` at which
the ball and the logarithm of `def:average` behave under the reversal at the loops
(`Config.AvgLoopsRevIn`, `lem:average`(i)), for every `L`.  In the Core's convention
`(θU)(b) = U(θ⁻¹b)` this is `M(θU) = θ M(U)`.  By `LatticeSymm.induction_on`: the generators are
upstream's `AverageHolo.avgG_translate`, `avgG_perm`, `avgG_refl`, with `lem:average`(i) at the
reflection in the direction of the bond (`avgZ_neg_of_loopsWith`), the condition being invariant
under the symmetries (`AvgLoopsRevIn.act`).

The source's `M` is a map on the oriented bonds, where (iv) holds for every complex
configuration (upstream's `avgG_*`).  `Config.blockAverage` stores the positive bonds only, the
negative ones being the inverses, and for it (iv) for every `h` is equivalent to `lem:average`(i)
at `W`; `AvgLoopsRevIn` is a sufficient, open condition for that.  It holds at the gauge fields
(`avgLoopsRevIn_of_isGField`) and at the configurations `e^{iB} V` near a gauge field `V` whose
loops lie strictly inside the ball (`eventually_avgLoopsRevIn`). -/
theorem blockAverage_act_scale {W : Config N (L * n)} (hW : W.AvgLoopsRevIn r L)
    (h : LatticeSymm n) :
    (act (h.scale L).bond W).blockAverage r L = act h.bond (W.blockAverage r L) := by
  induction h using LatticeSymm.induction_on generalizing W with
  | one => rw [LatticeSymm.scale_one, LatticeSymm.act_one, LatticeSymm.act_one]
  | mul a b ha hb =>
    rw [LatticeSymm.scale_mul, LatticeSymm.act_mul, hb (hW.act a), ha hW, LatticeSymm.act_mul]
  | translation t => exact blockAverage_act_translation W t
  | permute σ => exact blockAverage_act_permute W σ
  | reflection μ₀ => exact blockAverage_act_reflection μ₀ (hW.act _)

end Config

end CoreLean
