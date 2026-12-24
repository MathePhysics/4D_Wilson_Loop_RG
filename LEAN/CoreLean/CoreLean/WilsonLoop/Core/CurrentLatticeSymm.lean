module

public import CoreLean.Hessian
public import CoreLean.WilsonLoop.Core.LatticeTransport
public import CoreLean.WilsonLoop.Proof.LatticeInvariance

@[expose] public section

/-!
# The current and the plaquettes under the symmetries of the lattice

The current `J(U) = D^*_U F(U)` of a configuration (Core `def:current`, `eq:current`; upstream's
`CoreLean.current`) is the sum, over the six plaquettes which contain a bond `b`, of `π Im` of the
transport around the plaquette from `b_-` along `b` (`current_eq_orientedCurrent`): the backward
difference of `eq:backward-difference` conjugates the plaquette `p_{νμ}(x - e_ν)` to the corner
`x`.  Read on every oriented bond (`orientedCurrent`), this form makes the covariance of the
current under the symmetries `h(x) = O x + t` of the lattice transparent: the symmetry maps the six
closed paths of `b` onto those of `hb` (`LatticeSymm.map_bond_squarePath`), so
`J(hU)(b) = J(U)(hb)` on the oriented bonds (`orientedCurrent_pullback`), and at a reversed bond
the current is `J(U)(b⁻¹) = -Ad_{U(b)}⁻¹ J(U)(b)` (`orientedCurrent_rev`), the rule of the
transport of `1`-forms of Core `def:grid-maps`(iii) (`PairOn.transport`).  The Core uses this
covariance, together with that of the plaquettes, for the invariance of the regular fields
`𝔘(ε₀)` under the isometries of the torus (the proof of `prop:polarisation`(ii)).

## Main definitions

* `CoreLean.orientedCurrent a hG U b`: the current at the oriented bond `b`, as a sum over the six
  plaquettes of `b`.

## Main statements

* `CoreLean.current_eq_orientedCurrent`: `J(U)_μ(x) = J(U)(⟨x, x + e_μ⟩)`, for a configuration with
  values in the stabiliser of `𝔤^c` (for instance in `G` or `G^c`).
* `CoreLean.WilsonLoop.LatticeSymm.orientedCurrent_pullback`: `J(hU)(b) = J(U)(hb)`.
* `CoreLean.orientedCurrent_rev`: `J(U)(b⁻¹) = -Ad_{U(b)}⁻¹ J(U)(b)`.
* `CoreLean.WilsonLoop.LatticeSymm.norm_current_pullback`: `‖J(hU)(b)‖ = ‖J(U)(h_* b)‖` on the
  positive bonds, for a gauge field with values in `G`.
* `CoreLean.WilsonLoop.LatticeSymm.plaqDev_pullback`: `|(hU)(∂p) - 1| = |U(∂p') - 1|` with `p'` the
  image plaquette; `LatticeSymm.plaqDev_pullback_le`: a bound on all the positive plaquettes is
  invariant.

## References

* Core `def:current`, `eq:current`, `eq:backward-difference`, `lem:current-plaquettes`,
  `def:grid-maps`(iii), the proof of `prop:polarisation`(ii); [WL] `lem:lattice-invariance`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The current at the oriented bonds -/

/-- **The current at an oriented bond** `b = ⟨y, ± e_α⟩` (Core `def:current`, read on the six
plaquettes of `lem:current-plaquettes`): `a⁻³ Σ_{ν ≠ α} Σ_± π Im U(∂p)`, the transport around each
plaquette of `b` taken from `y` along `b`.  At a positive bond, for a configuration with values
in the stabiliser of `𝔤^c` (which contains `G` and `G^c`, so for every configuration of the
source), it is the current `J(U)` of `eq:current` (`current_eq_orientedCurrent`). -/
def orientedCurrent (a : ℂ) (hG : G.LieInput) (U : Config N n) (b : Bond n) : Mat :=
  (a ^ 3)⁻¹ • ∑ ν, if ν ≠ b.dir then
    ∑ t : Bool, piProj hG (imW (U.hol (squarePath b.site b.dir b.pos ν t))) else 0

/-- `π(-X) = -π X`. -/
theorem piProj_neg (hG : G.LieInput) (X : Mat) : piProj hG (-X) = -piProj hG X := by
  rw [← neg_one_smul ℂ X, proj_smul, neg_one_smul]

/-- **The current is the sum over the six plaquettes of the bond** (Core `eq:current`,
`eq:backward-difference`, `lem:current-plaquettes`): `J(U)_μ(x)` is `orientedCurrent` at the
positive bond `⟨x, x + e_μ⟩`, for a configuration with values in the stabiliser of `𝔤^c` (so that
`Ad` commutes with `π`, `lem:norms`(iii)).  The backward difference carries the plaquette
`p_{νμ}(x - e_ν)` to the corner `x`, where it is the transport around the plaquette from `x` along
`+e_μ` and then `-e_ν`; the plaquette `p_{νμ}(x)` enters with the sign `-1`, which reverses it. -/
theorem current_eq_orientedCurrent [NeZero N] (a : ℂ) (hG : G.LieInput) {U : Config N n}
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (μ : Fin 4) (x : Site n) :
    current a hG U μ x = orientedCurrent a hG U ⟨x, μ, true⟩ := by
  simp only [current, Ds2, orientedCurrent, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hν
  · have h₁ : U.hol (squarePath x μ true ν true) = (plaq U ν μ x)⁻¹ := by
      rw [← plaqPath_eq_squarePath, ← plaq, plaq_swap]
    have h₂ : U.hol (squarePath x μ true ν false) =
        U.val ⟨x, ν, false⟩ * plaq U ν μ (x - unit n ν) * (U.val ⟨x, ν, false⟩)⁻¹ := by
      rw [plaq_eq]
      simp only [squarePath, Config.hol, Config.val, Bond.plus, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, ite_true, Bool.false_eq_true, ite_false, Bool.not_false,
        Bool.not_true, mul_one]
      rw [show x + unit n μ - unit n ν - unit n μ = x - unit n ν by abel,
        show x - unit n ν + unit n ν = x by abel,
        show x - unit n ν + unit n μ = x + unit n μ - unit n ν by abel]
      group
    have hg : U.val ⟨x, ν, false⟩ ∈ G.lieCStabilizer := by
      simp only [Config.val, Bool.false_eq_true, ite_false]
      exact G.lieCStabilizer.inv_mem (hU _ _)
    rw [Fintype.sum_bool, h₁, h₂, imW_conj, imW_inv, piProj_neg]
    change a⁻¹ • (Ad _ ((a ^ 2)⁻¹ • _) - (a ^ 2)⁻¹ • _) =
      (a ^ 3)⁻¹ • (-_ + piProj hG (Ad (U.val ⟨x, ν, false⟩) _))
    rw [proj_Ad_of_mem_lieCStabilizer hG hg, Ad_smul, ← smul_sub, smul_smul, ← mul_inv,
      ← pow_succ', neg_add_eq_sub]
  · rw [smul_zero]

/-- **The current at a reversed bond** (Core `def:grid-maps`(iii): the `1`-forms are carried to
the reversed bonds by `𝐉(b⁻¹) = -Ad_{𝐔(b)}⁻¹ 𝐉(b)`): `J(U)(b⁻¹) = -Ad_{U(b)}⁻¹ J(U)(b)` for a
configuration with values in the stabiliser of `𝔤^c`.  The plaquettes of `b⁻¹` taken from `b_+` are
those of `b` taken from `b_-`, reversed and conjugated by `U(b)⁻¹` (`hol_squarePath_plus`). -/
theorem orientedCurrent_rev [NeZero N] (a : ℂ) (hG : G.LieInput) {U : Config N n}
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) (b : Bond n) :
    orientedCurrent a hG U b.rev = -Ad (U.val b)⁻¹ (orientedCurrent a hG U b) := by
  obtain ⟨y, α, s⟩ := b
  have hg : (U.val ⟨y, α, s⟩)⁻¹ ∈ G.lieCStabilizer := by
    refine G.lieCStabilizer.inv_mem ?_
    unfold Config.val
    split_ifs
    exacts [hU _ _, G.lieCStabilizer.inv_mem (hU _ _)]
  simp only [orientedCurrent, Bond.rev, hol_squarePath_plus]
  rw [Ad_smul, ← smul_neg, Ad_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · rw [Ad_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    set g := U.val ⟨y, α, s⟩
    rw [show g⁻¹ * (U.hol (squarePath y α s ν t))⁻¹ * g =
        g⁻¹ * (U.hol (squarePath y α s ν t))⁻¹ * g⁻¹⁻¹ by rw [inv_inv], imW_conj]
    change piProj hG (Ad g⁻¹ _) = _
    rw [proj_Ad_of_mem_lieCStabilizer hG hg, imW_inv, piProj_neg, Ad_neg]
  · simp [Ad]

namespace WilsonLoop

open GaugeGroup

/-- **The current is covariant under the symmetries of the lattice**: `J(hU)(b) = J(U)(hb)` on the
oriented bonds, `hU` being the pull-back `(hU)(b) = U(hb)` (the proof of `prop:polarisation`(ii),
Core `def:grid-maps`(iii)).  The symmetry maps the closed paths around the six plaquettes of `b`
onto those of `hb` (`LatticeSymm.map_bond_squarePath`). -/
theorem LatticeSymm.orientedCurrent_pullback (a : ℂ) (hG : G.LieInput) (h : LatticeSymm n)
    (V : GField G n) (b : Bond n) :
    orientedCurrent a hG (h.pullback V).toConfig b =
      orientedCurrent a hG V.toConfig (h.bond b) := by
  have e : ∀ γ, (h.pullback V).toConfig.hol γ = V.toConfig.hol (γ.map h.bond) := fun γ ↦
    congrArg Subtype.val (h.hol_pullback V γ)
  obtain ⟨x, μ, s⟩ := b
  change _ = orientedCurrent a hG V.toConfig ⟨h.site x, h.perm μ, s == h.sign μ⟩
  simp only [orientedCurrent, e, h.map_bond_squarePath]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp h.perm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [ne_eq, h.perm.injective.eq_iff]
  refine if_ctx_congr Iff.rfl (fun _ ↦ ?_) fun _ ↦ rfl
  rw [Fintype.sum_bool, Fintype.sum_bool]
  cases h.sign ν
  · simp only [Bool.true_beq, Bool.false_beq, Bool.not_false]
    exact add_comm _ _
  · simp only [Bool.true_beq, Bool.false_beq, Bool.not_true]

/-- **The norm of the current at an oriented bond** is that of the current at the positive bond
which carries it, for a gauge field with values in `G` (`orientedCurrent_rev`, `lem:norms`(iii):
`Ad` of an element of `G` preserves the operator norm). -/
theorem norm_orientedCurrent [NeZero N] (a : ℂ) (hG : G.LieInput) (V : GField G n) (b : Bond n) :
    ‖orientedCurrent a hG V.toConfig b‖ = ‖current a hG V.toConfig b.posCoord.1 b.posCoord.2‖ := by
  have hV : ∀ μ x, V.toConfig μ x ∈ G.lieCStabilizer := fun μ x ↦
    carrier_le_lieCStabilizer (V μ x).2
  obtain ⟨y, μ, _ | _⟩ := b
  · have e : (⟨y, μ, false⟩ : Bond n) = (⟨y - unit n μ, μ, true⟩ : Bond n).rev := by
      simp [Bond.rev, Bond.plus]
    rw [Bond.posCoord_mk_false, e, orientedCurrent_rev a hG hV, norm_neg,
      G.opNorm_Ad (G.carrier.inv_mem (V.val_mem _)), current_eq_orientedCurrent a hG hV]
  · rw [Bond.posCoord_mk_true, current_eq_orientedCurrent a hG hV]

/-- **The norm of the current is invariant under the symmetries of the lattice**:
`‖J(hU)(b)‖ = ‖J(U)(h_* b)‖` for the positive bonds `b`, `h_* b = h.imageBond b` being the
positive bond which carries `hb`, for a gauge field with values in `G` (the proof of
`prop:polarisation`(ii): the sets `𝔘(ε₀)` are invariant under the isometries of the torus). -/
theorem LatticeSymm.norm_current_pullback [NeZero N] (a : ℂ) (hG : G.LieInput)
    (h : LatticeSymm n) (V : GField G n) (b : Fin 4 × Site n) :
    ‖current a hG (h.pullback V).toConfig b.1 b.2‖ =
      ‖current a hG V.toConfig (h.imageBond b).1 (h.imageBond b).2‖ := by
  rw [current_eq_orientedCurrent (U := (h.pullback V).toConfig) a hG
      fun μ x ↦ carrier_le_lieCStabilizer ((h.pullback V) μ x).2,
    h.orientedCurrent_pullback, norm_orientedCurrent, h.posCoord_bond, Bond.posCoord_mk_true]

/-! ### The plaquettes -/

/-- **The plaquettes under the symmetries of the lattice**: `|(hU)(∂p) - 1| = |U(∂p') - 1|`, where
`p'` is the image of the plaquette `p = p_{μν}(x)`, with the directions `σμ`, `σν` and the corner
`squareBase` with the least coordinates, for a gauge field with values in `G` ([WL], the proof of
`lem:lattice-invariance`; `lem:norms`(ii)). -/
theorem LatticeSymm.plaqDev_pullback (h : LatticeSymm n) (V : GField G n)
    (p : Site n × Fin 4 × Fin 4) :
    plaqDev (h.pullback V) p = plaqDev V (squareBase (h.site p.1) (h.perm p.2.1) (h.sign p.2.1)
      (h.perm p.2.2) (h.sign p.2.2), h.perm p.2.1, h.perm p.2.2) := by
  obtain ⟨x, μ, ν⟩ := p
  set z := squareBase (h.site x) (h.perm μ) (h.sign μ) (h.perm ν) (h.sign ν)
  have e : plaq (h.pullback V).toConfig μ ν x =
      V.toConfig.hol (squarePath (h.site x) (h.perm μ) (h.sign μ) (h.perm ν) (h.sign ν)) := by
    rw [← h.map_bond_plaqPath]
    exact congrArg Subtype.val (h.hol_pullback V (plaqPath μ ν x))
  obtain ⟨g, hg, e'⟩ := exists_hol_squarePath_eq_conj (K := G.carrier) (U := V.toConfig)
    (fun μ x ↦ (V μ x).2)
    (h.site x) (h.perm μ) (h.perm ν) (h.sign μ) (h.sign ν)
  have hconj : ∀ Q : GLN, hs (((g * Q * g⁻¹ : GLN) : Mat) - 1) = hs ((Q : Mat) - 1) := fun Q ↦ by
    conv_rhs => rw [← G.hs_Ad hg, ← Ad_sub_one]
    simp [Ad]
  ext
  simp only [coe_plaqDev]
  rw [e, e', hconj]
  split_ifs
  · rfl
  · rw [← plaq_swap]
    exact congrArg NNReal.toReal (plaqDev_swap V z (h.perm μ) (h.perm ν))

/-- **A bound on the positive plaquettes is invariant under the symmetries of the lattice**: if
`|U(∂p) - 1| ≤ c` for the positive plaquettes `p_{μν}(x)`, `μ < ν`, of the lattice, then the same
holds for `hU`, for a gauge field with values in `G` (`plaqDev_pullback`, `plaqDev_swap`: the image
of a positive plaquette is a plaquette of either orientation). -/
theorem LatticeSymm.plaqDev_pullback_le (h : LatticeSymm n) {V : GField G n} {c : ℝ}
    (hV : ∀ p : Site n × Fin 4 × Fin 4, p.2.1 < p.2.2 → (plaqDev V p : ℝ) ≤ c)
    {p : Site n × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2) : (plaqDev (h.pullback V) p : ℝ) ≤ c := by
  rw [h.plaqDev_pullback]
  rcases lt_or_gt_of_ne (h.perm.injective.ne hp.ne) with hlt | hgt
  · exact hV _ hlt
  · rw [← plaqDev_swap]
    exact hV _ hgt

end WilsonLoop

end CoreLean
