module

public import CoreLean.CloseTransports
public import CoreLean.RetainedDataExtension
public import CoreLean.WilsonLoop.Core.BlockAverageLocality
public import CoreLean.WilsonLoop.Core.BlockAverageNearOne
public import CoreLean.WilsonLoop.GaugeGroup.ExpUnitary
public import CoreLean.WilsonLoop.GaugeGroup.Representation
public import CoreLean.WilsonLoop.Lattice.BondLoopBound
public import CoreLean.WilsonLoop.Lattice.StraightTransport
public import CoreLean.WilsonLoop.Proof.FlatHolonomy

/-!
# The coarse loop — [WL] `lem:coarse-loop`

Let `U` be a gauge field with values in `G` on a periodic lattice, all of whose plaquettes are
within `t` of `1`, and let `M^k U` be its `k`-fold average, a field on the lattice whose spacing
is `L^k` times larger.  If `a₄ L^{2k} t ≤ min (1/10, log (1 + r_G))` with `a₄ = 7.2`, then

* (i) on every bond `c` of the coarse lattice, `(M^k U)(c) = e^{iE_c} T_c(U)` with `E_c ∈ 𝔤` and
  `‖E_c‖ ≤ a₄ L^{2k} t`, where `T_c(U)` is the transport of `U` along the straight path of the
  fine bonds of `c`;
* (ii) for every path `C` of `P` bonds of the coarse lattice and every irreducible unitary
  representation `π` with the character `χ`,
  `|χ(U(C)) - χ((M^k U)(C))| ≤ e^{c_π a₄ P L^{2k} t} - 1`

([WL] `lem:coarse-loop`).  This compares the Wilson loops of the background field at the stopping
step with the Wilson loops of the field of the unit lattice ([WL] `cor:background-stopping`).

## Main definitions

* `CoreLean.Config.IsLieMove G ε W T`: on every positive bond `W(b) = e^{iE_b} T(b)` with
  `E_b ∈ 𝔤` and `‖E_b‖ ≤ ε`.
* `CoreLean.WilsonLoop.coarseLoopConst`: the constant `a₄ = 7.2`.

## Main statements

* `CoreLean.Config.IsLieMove.blockAverage`: one step.  If `W` is a move of `T` by at most `ε`, and
  the plaquettes of `T` are within `τ` of `1`, then `M(W)` is a move of the straight transports of
  `T` by at most `1.06 (1.06 (3L²τ + 6Lε) + Lε)`.
* `CoreLean.WilsonLoop.isLieMove_averagePow_straightPow`: [WL] `lem:coarse-loop`(i).
* `CoreLean.WilsonLoop.GField.norm_character_hol_sub_le_of_isLieMove`: the characters of the
  transports of two fields, of which one is a move of the other by at most `ε`, along a path of
  `P` bonds differ by at most `c_π P ε`.
* `CoreLean.WilsonLoop.norm_character_hol_sub_character_hol_averagePow_le`: [WL]
  `lem:coarse-loop`(ii) with the bound `c_π a₄ P L^{2k} t`;
  `CoreLean.WilsonLoop.norm_character_hol_sub_character_hol_averagePow_le_exp`: the statement of
  [WL].

## Implementation notes

* The lemma is proved by induction on `k` in the form which the recursion of
  `CoreLean.WilsonLoop.averagePow` gives, `M^{k+1} = M^k ∘ M`: for fields `W`, `T` of which `W` is
  a move of `T` by at most `ε ≤ a₄ τ` and `T` has its plaquettes within `τ` of `1`, `M^k W` is a
  move of the straight transports of `T` by at most `a₄ L^{2k} τ`
  (`isLieMove_averagePow_straightPow_of_isLieMove`).  [WL] `lem:coarse-loop`(i) is the case
  `W = T = U`; its induction is on the last step, `M^{j+1} = M ∘ M^j`, with `W = M^j U` and `T`
  the straight transports of `U`.
* Statement (i) of [WL] is for every `0 ≤ j ≤ k` under the condition at `k`.  Here it is stated
  for `k` under the condition at `k`, for a field on any lattice `k` steps finer than a lattice
  with `n ≥ 1` sites per side; the statement of [WL] at `j` is this one for the lattice with
  `L^{k-j} n` sites per side, whose condition is weaker.
* The hypothesis is `a₄ L^{2k} t ≤ min (1/10, r_G)`, which `≤ min (1/10, log (1 + r_G))` implies,
  and `L ≥ 15` in the place of `L ≥ 21`: the deviations of products of unitary matrices are
  bounded additively (`‖gh - 1‖ ≤ ‖g - 1‖ + ‖h - 1‖`), where [WL] uses `eq:product-deviation`,
  and the logarithm is taken once at each level, of `e^{iX_c} R_c`, where [WL] takes the logarithm
  of `R_c` first.  The step of the induction then needs
  `1.06 (1.06 (3/a₄ + 6/L) + 1/L) ≤ 1`, which holds for `a₄ = 7.2` and `L ≥ 15`
  (for `L ≥ 21` it holds for every `a₄ ≥ 5.37`).  The constant `a₄ = 7.2` of [WL] is kept.
* In (ii) the path need not be closed, and the bound is `c_π a₄ P L^{2k} t`, which is at most
  `e^{c_π a₄ P L^{2k} t} - 1`.
* [WL] states the lemma for `d = 4`, the dimension of the lattice `Site n` of `CoreLean`; in
  dimension `d` the constant is `a₄ = 0.3 (d - 1)(d + 4)`.
* The number `r_G` of [WL] is any `r` with `CoreLean.GaugeGroup.IsLogRadius G r`, and the average
  is the one formed with it (`CoreLean.WilsonLoop.blockAverage`).  [WL] also asks `r_G ≤ 1/10`,
  which is not used.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:coarse-loop`,
  `eq:average`, `eq:log-bound`, `lem:coarse-loop`, `eq:chart-condition`, `eq:coarse-loop`,
  `eq:loop-area`, `eq:loop-deviation`, `eq:new-level`, `eq:coarse-holonomy`.
* Core, `def:average`, `def:block-paths`.
-/

@[expose] public section

open Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths LatticeKappa

/-! ### Moves in the chart of the group -/

namespace Config

/-- **`W` is a move of `T` by at most `ε` in the chart of `G`**: on every positive bond
`W(b) = e^{iE_b} T(b)` with `E_b ∈ 𝔤` and `‖E_b‖ ≤ ε` (the form of [WL] `lem:coarse-loop`(i),
`(M^j U)(c) = e^{iE_c} T_c(U)`). -/
def IsLieMove (G : GaugeGroup N) (ε : ℝ) (W T : Config N n) : Prop :=
  ∀ μ x, ∃ E ∈ G.lie, ‖E‖ ≤ ε ∧ W μ x = expU (I • E) * T μ x

namespace IsLieMove

variable {ε ε' : ℝ} {W T : Config N n}

/-- A configuration is a move of itself by `0`. -/
theorem refl (hε : 0 ≤ ε) (T : Config N n) : IsLieMove G ε T T :=
  fun _ _ ↦ ⟨0, G.zero_mem_lie, by simpa using hε, by simp⟩

theorem mono (h : IsLieMove G ε W T) (hε : ε ≤ ε') : IsLieMove G ε' W T := fun μ x ↦ by
  obtain ⟨E, hE, hEε, e⟩ := h μ x
  exact ⟨E, hE, hEε.trans hε, e⟩

/-- The bound of a move is nonnegative. -/
theorem nonneg [NeZero n] (h : IsLieMove G ε W T) : 0 ≤ ε := by
  obtain ⟨E, -, hEε, -⟩ := h 0 0
  exact (norm_nonneg E).trans hEε

/-- The values of a move by at most `ε` on the bonds of either orientation are within `ε` of
those of the field: `‖W(b) T(b)⁻¹ - 1‖ ≤ ε`, since `‖e^{iE} - 1‖ ≤ ‖E‖`. -/
theorem norm_val_mul_inv_sub_one_le [NeZero n] (h : IsLieMove G ε W T) (hW : W.IsGaugeField)
    (hT : T.IsGaugeField) (b : Bond n) :
    ‖((W.val b * (T.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ ε := by
  refine RetainedVariational.dataExtension_oriented_ratio W T hW hT Set.univ (fun μ x _ _ ↦ ?_)
    b trivial trivial
  obtain ⟨E, hE, hEε, e⟩ := h μ x
  rw [e, mul_inv_cancel_right]
  exact (norm_expU_I_smul_sub_one_le hE.1).trans hEε

/-- The transports of a move by at most `ε` along a path of `P` bonds are within `P ε` of those of
the field: `‖W(γ) T(γ)⁻¹ - 1‖ ≤ |γ| ε` (upstream's `hol_ratio`). -/
theorem norm_hol_mul_inv_sub_one_le [NeZero n] (h : IsLieMove G ε W T) (hW : W.IsGaugeField)
    (hT : T.IsGaugeField) (γ : List (Bond n)) :
    ‖((W.hol γ * (T.hol γ)⁻¹ : GLN) : Mat) - 1‖ ≤ γ.length * ε :=
  hol_ratio hW hT γ fun b _ ↦ h.norm_val_mul_inv_sub_one_le hW hT b

/-! ### One step of the average -/

open BlockPaths AverageHolo Average WilsonLoop in
/-- **One step of [WL] `lem:coarse-loop`(i)** (`eq:loop-deviation`, `eq:new-level`).  Let `W` and
`T` be gauge fields with values in `G` on the lattice with `L * n` sites per side, `L` odd, such
that `W` is a move of `T` by at most `ε` and the plaquettes of `T` are within `τ` of `1`, and let
`s = 1.06 (3L²τ + 6Lε) + Lε ≤ min (1/10, r_G)`.  Then the average `M(W)` is a move, by at most
`1.06 s`, of the straight transports of `T` on the lattice whose spacing is `L` times larger.

In the proof, a loop `ℓ` of a bond `c` has at most `6L` bonds and is contracted across at most
`3L²` plaquettes, so that `‖W(ℓ) - 1‖ ≤ 3L²τ + 6Lε` (`eq:loop-area`, `eq:loop-deviation`); its
logarithm lies in `i𝔤` and has norm at most `1.06 (3L²τ + 6Lε)` (`eq:log-bound`), and so does
the exponent `β_c` of the average.  With `W([c]) = R_c T([c])`, `‖R_c - 1‖ ≤ Lε`, the element
`e^{iβ_c} R_c` of `G` is within `s` of `1`, and it is `e^{iE}` with `E ∈ 𝔤`, `‖E‖ ≤ 1.06 s`. -/
theorem blockAverage {r : ℝ} {L : ℕ} [NeZero n] [NeZero (L * n)] {ε τ : ℝ}
    {W T : Config N (L * n)} (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L)
    (hW : IsGField G W) (hT : IsGField G T) (h : IsLieMove G ε W T)
    (hP : PlaqBound T Set.univ τ) (hτ : 0 ≤ τ)
    (hs : 1.06 * (3 * (L : ℝ) ^ 2 * τ + 6 * L * ε) + L * ε ≤ min (1 / 10) r) :
    IsLieMove G (1.06 * (1.06 * (3 * (L : ℝ) ^ 2 * τ + 6 * L * ε) + L * ε))
      (W.blockAverage r L) (T.straight L) := by
  intro μ y
  have hε := h.nonneg
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set s₁ : ℝ := 3 * (L : ℝ) ^ 2 * τ + 6 * L * ε with hs₁
  have hs₁0 : 0 ≤ s₁ := by positivity
  have hLε : 0 ≤ L * ε := by positivity
  have hs₁r : s₁ ≤ r := by linarith [hs.trans (min_le_right _ _)]
  have hs₁t : s₁ ≤ 1 / 10 := by linarith [hs.trans (min_le_left _ _)]
  have hWg := hW.gauge
  have hTg := hT.gauge
  -- the loops of the bond are within `s₁` of `1`
  have hloop : ∀ (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)),
      ‖((W.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') : GLN) :
        Mat) - 1‖ ≤ s₁ := fun x Γ Γ' ↦ by
    set ℓ := lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ'
    have h1 := h.norm_hol_mul_inv_sub_one_le hWg hTg ℓ
    have h2 := Config.norm_hol_lpathZ_sub_one_le hTg hτ hP (scaleSite L y) μ x Γ Γ'
    have hlen : ((ℓ.length : ℕ) : ℝ) ≤ 6 * L := by
      exact_mod_cast length_lpathZ_le hL (scaleSite L y) μ x Γ Γ'
    have e : W.hol ℓ = W.hol ℓ * (T.hol ℓ)⁻¹ * T.hol ℓ := by rw [inv_mul_cancel_right]
    rw [e]
    refine (norm_mul_sub_one_le ((hol_isU hWg _).mul (hol_isU hTg _).inv)).trans ?_
    have : (ℓ.length : ℝ) * ε ≤ 6 * L * ε := mul_le_mul_of_nonneg_right hlen hε
    linarith
  -- the average takes the first branch of `eq:average`
  unfold Config.blockAverage avgG avgZ
  have hmem : ∀ x Γ Γ', loop
      (fun x Γ ↦ W.hol (stair (scaleSite L y) (offP (L / 2) x) (ordG (L / 2) x Γ) 0))
      (fun x ↦ W.hol (segZ μ (ofs (scaleSite L y) (offP (L / 2) x)) (L : ℤ)))
      (fun x Γ' ↦ W.hol (stair (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (offP (L / 2) x)
        (ordG (L / 2) x Γ') 0)) (W.hol (segZ μ (scaleSite L y) (L : ℤ))) x Γ Γ' ∈ G.carrier :=
    fun x Γ Γ' ↦ by rw [loop_eq_holZ]; exact hW.hol_mem _
  have hball : ∀ x Γ Γ', InBall r (loop
      (fun x Γ ↦ W.hol (stair (scaleSite L y) (offP (L / 2) x) (ordG (L / 2) x Γ) 0))
      (fun x ↦ W.hol (segZ μ (ofs (scaleSite L y) (offP (L / 2) x)) (L : ℤ)))
      (fun x Γ' ↦ W.hol (stair (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (offP (L / 2) x)
        (ordG (L / 2) x Γ') 0)) (W.hol (segZ μ (scaleSite L y) (L : ℤ))) x Γ Γ') :=
    fun x Γ Γ' ↦ by rw [loop_eq_holZ]; exact (hloop x Γ Γ').trans hs₁r
  rw [avg, ite_eq_left hball]
  set β := beta logU
      (fun x Γ ↦ W.hol (stair (scaleSite L y) (offP (L / 2) x) (ordG (L / 2) x Γ) 0))
      (fun x ↦ W.hol (segZ μ (ofs (scaleSite L y) (offP (L / 2) x)) (L : ℤ)))
      (fun x Γ' ↦ W.hol (stair (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (offP (L / 2) x)
        (ordG (L / 2) x Γ') 0)) (W.hol (segZ μ (scaleSite L y) (L : ℤ))) with hβ
  -- the exponent of the average lies in `𝔤` and is at most `1.06 s₁`
  have hβlie : β ∈ G.lie := GaugeGroup.beta_logU_mem_lie hG hr _ _ _ _ hmem hball
  have hβn : ‖β‖ ≤ 1.06 * s₁ := by
    refine norm_beta_le (by positivity) fun x Γ Γ' ↦ ?_
    obtain ⟨A, hA, hAπ, hexp, hlog, -⟩ := hr.chart _ (hmem x Γ Γ') (hball x Γ Γ')
    rw [logU, hlog, norm_smul, norm_I, one_mul]
    refine norm_le_of_norm_exp_I_smul_sub_one_le hA.1 hAπ.le hs₁0 hs₁t ?_
    rw [hexp, loop_eq_holZ]
    exact (hloop x Γ Γ').trans (by linarith [Real.add_one_le_exp s₁])
  -- the straight transports
  set k := W.hol (segZ μ (scaleSite L y) (L : ℤ)) with hk
  set k₀ := T.hol (segZ μ (scaleSite L y) (L : ℤ)) with hk₀
  have hkk : ‖((k * k₀⁻¹ : GLN) : Mat) - 1‖ ≤ L * ε := by
    have := h.norm_hol_mul_inv_sub_one_le hWg hTg (segZ μ (scaleSite L y) (L : ℤ))
    rwa [length_segZ, Int.natAbs_natCast] at this
  -- the element `e^{iβ} R_c` of `G` is within `1.06 s₁ + Lε` of `1`
  have hEβ : expU (I • β) ∈ G.carrier := by simpa using hβlie.2 1
  set Q : GLN := expU (I • β) * (k * k₀⁻¹) with hQ
  have hQmem : Q ∈ G.carrier :=
    G.carrier.mul_mem hEβ (G.carrier.mul_mem (hW.hol_mem _) (G.carrier.inv_mem (hT.hol_mem _)))
  have hQn : ‖(Q : Mat) - 1‖ ≤ 1.06 * s₁ + L * ε :=
    (norm_mul_sub_one_le (isU_expU_I_smul hβlie.1)).trans
      (add_le_add ((norm_expU_I_smul_sub_one_le hβlie.1).trans hβn) hkk)
  obtain ⟨E, hE, hEπ, hexp, -, -⟩ := hr.chart Q hQmem (hQn.trans (hs.trans (min_le_right _ _)))
  refine ⟨E, hE, ?_, ?_⟩
  · refine norm_le_of_norm_exp_I_smul_sub_one_le hE.1 hEπ.le (by positivity)
      (hs.trans (min_le_left _ _)) ?_
    rw [hexp]
    exact hQn.trans (by linarith [Real.add_one_le_exp (1.06 * s₁ + L * ε)])
  · have e : expU (I • E) = Q := Units.ext (by rw [expU_val, hexp])
    rw [e, hQ, straight_apply_eq_hol_segZ, ← hk₀]
    group

end IsLieMove

end Config

namespace WilsonLoop

open Config

/-! ### The characters of the transports of a move -/

namespace Irrep

/-- `‖π(g h) - 1‖ ≤ ‖π(g) - 1‖ + ‖π(h) - 1‖` for a unitary representation `π`
(`π(gh) - 1 = (π(g) - 1) + π(g)(π(h) - 1)` and `‖π(g)‖ = 1`). -/
theorem norm_toHom_mul_sub_one_le (π : Irrep G) (g h : G.carrier) :
    ‖(π.toHom (g * h) : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ ≤
      ‖(π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ +
        ‖(π.toHom h : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ := by
  have e : (π.toHom (g * h) : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1 =
      ((π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1) +
        (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) *
          ((π.toHom h : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1) := by
    rw [map_mul, Submonoid.coe_mul]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_mul_le _ _).trans ?_
  rw [π.norm_toHom, one_mul]

end Irrep

namespace GField

variable {ε : ℝ} {W T : GField G n}

/-- For a gauge field `W` which is a move of `T` by at most `ε`, and a unitary representation
`π`, `‖π(W(b) T(b)⁻¹) - 1‖ ≤ c_π ε` on the bonds of either orientation: on a positive bond
`W(b) T(b)⁻¹ = e^{iE}`, on a negative one it is a conjugate of `e^{-iE}`
([WL] `eq:representation-constant`; the proof of `lem:coarse-loop`(ii),
"`E_{c⁻¹} = -T_c⁻¹ E_c T_c` for a bond traversed against its orientation"). -/
theorem norm_toHom_val_mul_inv_sub_one_le [NeZero n]
    (h : IsLieMove G ε W.toConfig T.toConfig) (π : Irrep G) (b : Bond n) :
    ‖(π.toHom (W.val b * (T.val b)⁻¹) : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ ≤
      π.repConst * ε := by
  obtain ⟨x, μ, s⟩ := b
  cases s
  · obtain ⟨E, hE, hEε, e⟩ := h μ (x - unit n μ)
    have hE' := G.neg_mem_lie hE
    have e' : W.val ⟨x, μ, false⟩ * (T.val ⟨x, μ, false⟩)⁻¹ =
        (T μ (x - unit n μ))⁻¹ * ⟨expU (I • -E), by simpa using hE'.2 1⟩ *
          (T μ (x - unit n μ))⁻¹⁻¹ := by
      rw [val_neg, val_neg]
      refine Subtype.ext (Units.ext ?_)
      have e₂ : ((W μ (x - unit n μ) : G.carrier) : GLN) =
          expU (I • E) * ((T μ (x - unit n μ) : G.carrier) : GLN) := e
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, e₂, smul_neg, ← expU_inv]
      group
    rw [e', π.norm_toHom_conj_sub_one]
    refine (π.norm_toHom_expU_sub_one_le hE').trans ?_
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left hEε π.repConst_nonneg
  · obtain ⟨E, hE, hEε, e⟩ := h μ x
    have e' : W.val ⟨x, μ, true⟩ * (T.val ⟨x, μ, true⟩)⁻¹ =
        ⟨expU (I • E), by simpa using hE.2 1⟩ := by
      rw [val_pos, val_pos]
      refine Subtype.ext ?_
      have e₂ : ((W μ x : G.carrier) : GLN) = expU (I • E) * ((T μ x : G.carrier) : GLN) := e
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, e₂]
      group
    rw [e']
    exact (π.norm_toHom_expU_sub_one_le hE).trans
      (mul_le_mul_of_nonneg_left hEε π.repConst_nonneg)

/-- For a gauge field `W` which is a move of `T` by at most `ε`, a unitary representation `π`,
and a path `γ` of `P` bonds, `‖π(W(γ) T(γ)⁻¹) - 1‖ ≤ c_π P ε` ([WL] `eq:coarse-holonomy`:
`W(γ) T(γ)⁻¹` is the ordered product of the conjugates of the `W(b) T(b)⁻¹`). -/
theorem norm_toHom_hol_mul_inv_sub_one_le [NeZero n]
    (h : IsLieMove G ε W.toConfig T.toConfig) (π : Irrep G) (γ : List (Bond n)) :
    ‖(π.toHom (W.hol γ * (T.hol γ)⁻¹) : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ ≤
      π.repConst * ε * γ.length := by
  induction γ with
  | nil => simp [hol_eq_prod]
  | cons b γ ih =>
    have e : W.hol (b :: γ) * (T.hol (b :: γ))⁻¹ =
        W.val b * (T.val b)⁻¹ * (T.val b * (W.hol γ * (T.hol γ)⁻¹) * (T.val b)⁻¹) := by
      rw [hol_cons, hol_cons]
      group
    rw [e]
    refine (π.norm_toHom_mul_sub_one_le _ _).trans ?_
    rw [π.norm_toHom_conj_sub_one]
    refine (add_le_add (norm_toHom_val_mul_inv_sub_one_le h π b) ih).trans (le_of_eq ?_)
    rw [List.length_cons]
    push_cast
    ring

/-- **The characters of the transports of a move**: for a gauge field `W` which is a move of `T`
by at most `ε`, an irreducible unitary representation `π` with the character `χ`, and a path `γ`
of `P` bonds, `|χ(W(γ)) - χ(T(γ))| ≤ c_π P ε` ([WL], the proof of `lem:coarse-loop`(ii):
`|(dim π)⁻¹ Tr ((π(R) - 1) π(H))| ≤ ‖π(R) - 1‖` for a unitary `π(H)`). -/
theorem norm_character_hol_sub_le_of_isLieMove [NeZero n]
    (h : IsLieMove G ε W.toConfig T.toConfig) (π : Irrep G) (γ : List (Bond n)) :
    ‖π.character (W.hol γ) - π.character (T.hol γ)‖ ≤ π.repConst * ε * γ.length := by
  set R := W.hol γ * (T.hol γ)⁻¹ with hR
  have e : W.hol γ = R * T.hol γ := by rw [hR, inv_mul_cancel_right]
  have e₂ : π.character (W.hol γ) - π.character (T.hol γ) =
      ntr (((π.toHom R : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1) *
        (π.toHom (T.hol γ) : Matrix (Fin π.dim) (Fin π.dim) ℂ)) := by
    rw [e, Irrep.character, Irrep.character, map_mul, Submonoid.coe_mul, sub_mul, one_mul,
      ntr_sub]
  rw [e₂]
  refine ((norm_ntr_le_hs π.dim_pos _).trans (hs_le_opNorm π.dim_pos _)).trans ?_
  refine (norm_mul_le _ _).trans ?_
  rw [π.norm_toHom, mul_one]
  exact norm_toHom_hol_mul_inv_sub_one_le h π γ

end GField

/-! ### The coarse loop -/

/-- The constant `a₄ = 7.2` of [WL] `lem:coarse-loop`: `a₄ = 0.3 (d - 1)(d + 4)` at `d = 4`. -/
def coarseLoopConst : ℝ := 7.2

@[inherit_doc] scoped notation "a₄" => coarseLoopConst

theorem coarseLoopConst_pos : 0 < a₄ := by norm_num [coarseLoopConst]

section CoarseLoop

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {L : ℕ} [NeZero L]

include hr in
/-- **[WL] `lem:coarse-loop`(i), in the form of the induction.**  Let `L ≥ 15` be odd, and let
`W`, `T` be gauge fields with values in `G` on the lattice `k` steps finer than the lattice with
`n` sites per side, such that `W` is a move of `T` by at most `ε ≤ a₄ τ` and the plaquettes of `T`
are within `τ` of `1`.  If `a₄ L^{2k} τ ≤ min (1/10, r_G)`, the `k`-fold average `M^k W` is a move,
by at most `a₄ L^{2k} τ`, of the straight transports of `T` along the bonds of the lattice with `n`
sites per side.

The step of the induction is `Config.IsLieMove.blockAverage`: `M W` is a move of the straight
transports of `T`, whose plaquettes are within `L²τ` of `1` (`Config.plaqBound_straight`), by at
most `1.06 (1.06 (3L²τ + 6Lε) + Lε) ≤ a₄ L²τ` (`eq:new-level`). -/
theorem isLieMove_averagePow_straightPow_of_isLieMove (hL : Odd L) (hL15 : 15 ≤ L) :
    ∀ (k : ℕ) {n : ℕ} [NeZero n] {W T : GField G (fineSize L n k)} {ε τ : ℝ},
      IsLieMove G ε W.toConfig T.toConfig → PlaqBound T.toConfig Set.univ τ → 0 ≤ τ →
      ε ≤ a₄ * τ → a₄ * (L : ℝ) ^ (2 * k) * τ ≤ min (1 / 10) r →
      IsLieMove G (a₄ * (L : ℝ) ^ (2 * k) * τ) (averagePow G hr L k W).toConfig
        (GField.straightPow L k T).toConfig
  | 0, n, _, W, T, ε, τ, h, _, _, hε, _ => by
    have e : a₄ * (L : ℝ) ^ (2 * 0) * τ = a₄ * τ := by simp
    rw [e]
    exact h.mono hε
  | k + 1, n, _, W, T, ε, τ, h, hP, hτ, hε, hs => by
    have hε0 := h.nonneg
    have hL1 : (15 : ℝ) ≤ L := by exact_mod_cast hL15
    have hLpow : (1 : ℝ) ≤ (L : ℝ) ^ (2 * k) := one_le_pow₀ (by linarith)
    have hpow : (L : ℝ) ^ (2 * (k + 1)) = (L : ℝ) ^ (2 * k) * (L : ℝ) ^ 2 := by ring
    have hLτ : 0 ≤ (L : ℝ) ^ 2 * τ := by positivity
    -- `Lε ≤ a₄ L τ ≤ (a₄/15) L²τ`
    have hLε : (L : ℝ) * ε ≤ a₄ / 15 * ((L : ℝ) ^ 2 * τ) := by
      have h1 : (L : ℝ) * ε ≤ L * (a₄ * τ) := mul_le_mul_of_nonneg_left hε (by linarith)
      have h2 : (15 : ℝ) * (L * τ) ≤ L * (L * τ) :=
        mul_le_mul_of_nonneg_right hL1 (by positivity)
      rw [coarseLoopConst] at h1 ⊢
      nlinarith
    -- the bound of the step is at most `a₄ L²τ`
    have hstep : 1.06 * (1.06 * (3 * (L : ℝ) ^ 2 * τ + 6 * L * ε) + L * ε) ≤
        a₄ * ((L : ℝ) ^ 2 * τ) := by
      rw [coarseLoopConst] at hLε ⊢
      nlinarith
    have hs' : 1.06 * (3 * (L : ℝ) ^ 2 * τ + 6 * L * ε) + L * ε ≤ min (1 / 10) r := by
      refine le_trans ?_ hs
      have : a₄ * ((L : ℝ) ^ 2 * τ) ≤ a₄ * (L : ℝ) ^ (2 * (k + 1)) * τ := by
        rw [hpow, coarseLoopConst]
        nlinarith
      have hL0 : 0 ≤ (L : ℝ) * ε := by positivity
      nlinarith
    have h₁ := h.blockAverage G.lieInput_of_compactSpace hr hL W.isGField_toConfig
      T.isGField_toConfig hP hτ hs'
    have hP₁ := Config.plaqBound_straight T.isGaugeField_toConfig hτ hP
    have ih := isLieMove_averagePow_straightPow_of_isLieMove hL hL15 k
      (W := blockAverage G hr L W) (T := T.straight L) h₁ hP₁ hLτ hstep
      (by rw [← mul_assoc, mul_assoc a₄, ← hpow]; exact hs)
    rw [averagePow_succ, GField.straightPow_succ]
    convert ih using 1
    rw [hpow]
    ring

include hr in
/-- **[WL] `lem:coarse-loop`(i).**  Let `L ≥ 15` be odd, and let `U` be a gauge field with values
in `G` on the lattice `k` steps finer than the lattice with `n` sites per side, whose plaquettes
are all within `t` of `1`.  If `a₄ L^{2k} t ≤ min (1/10, r_G)` with `a₄ = 7.2`, then for every
bond `c` of the lattice with `n` sites per side there is `E_c ∈ 𝔤` with
`(M^k U)(c) = e^{iE_c} T_c(U)` and `‖E_c‖ ≤ a₄ L^{2k} t`, where `T_c(U)` is the transport of `U`
along the straight path of the fine bonds of `c` (`GField.straightPow`): `M^k U` is a move of the
straight transports of `U` by at most `a₄ L^{2k} t` (`Config.IsLieMove`).

[WL] asks `L ≥ 21` and `a₄ L^{2k} t ≤ min (1/10, log (1 + r_G))`, which is stronger
(`LatticeBox.min_log_one_add_le_min`). -/
theorem isLieMove_averagePow_straightPow (hL : Odd L) (hL15 : 15 ≤ L) (k : ℕ) {n : ℕ} [NeZero n]
    {U : GField G (fineSize L n k)} {t : ℝ} (hU : PlaqBound U.toConfig Set.univ t) (ht : 0 ≤ t)
    (hs : a₄ * (L : ℝ) ^ (2 * k) * t ≤ min (1 / 10) r) :
    IsLieMove G (a₄ * (L : ℝ) ^ (2 * k) * t) (averagePow G hr L k U).toConfig
      (GField.straightPow L k U).toConfig :=
  isLieMove_averagePow_straightPow_of_isLieMove hr hL hL15 k (IsLieMove.refl le_rfl _) hU ht
    (mul_nonneg coarseLoopConst_pos.le ht) hs

include hr in
/-- **[WL] `lem:coarse-loop`(ii), with a linear bound.**  Under the hypotheses of
`isLieMove_averagePow_straightPow`, for every path `C` of `P` bonds of the lattice with `n` sites
per side and every irreducible unitary representation `π` with the character `χ`,
`|χ(U(C)) - χ((M^k U)(C))| ≤ c_π a₄ P L^{2k} t`, where `U(C)` is the transport of `U` along `C`
read on the fine lattice (`refinePathPow`).  The path need not be closed. -/
theorem norm_character_hol_sub_character_hol_averagePow_le (hL : Odd L) (hL15 : 15 ≤ L) (k : ℕ)
    {n : ℕ} [NeZero n] {U : GField G (fineSize L n k)} {t : ℝ}
    (hU : PlaqBound U.toConfig Set.univ t) (ht : 0 ≤ t)
    (hs : a₄ * (L : ℝ) ^ (2 * k) * t ≤ min (1 / 10) r) (π : Irrep G) (C : List (Bond n)) :
    ‖π.character (U.hol (refinePathPow L k C)) - π.character ((averagePow G hr L k U).hol C)‖ ≤
      π.repConst * a₄ * C.length * (L : ℝ) ^ (2 * k) * t := by
  rw [← GField.hol_straightPow, norm_sub_rev]
  refine (GField.norm_character_hol_sub_le_of_isLieMove
    (isLieMove_averagePow_straightPow hr hL hL15 k hU ht hs) π C).trans_eq ?_
  ring

include hr in
/-- **[WL] `lem:coarse-loop`(ii), `eq:coarse-loop`.**  Let `L ≥ 15` be odd, `U` a gauge field with
values in `G` on the lattice `k` steps finer than the lattice with `n` sites per side, whose
plaquettes are all within `t` of `1`, and `a₄ L^{2k} t ≤ min (1/10, log (1 + r_G))`
(`eq:chart-condition`).  Then for every path `C` of `P` bonds of the lattice with `n` sites per
side and every irreducible unitary representation `π` with the character `χ`,
`|χ(U(C)) - χ((M^k U)(C))| ≤ e^{c_π a₄ P L^{2k} t} - 1`. -/
theorem norm_character_hol_sub_character_hol_averagePow_le_exp (hL : Odd L) (hL15 : 15 ≤ L)
    (k : ℕ) {n : ℕ} [NeZero n] {U : GField G (fineSize L n k)} {t : ℝ}
    (hU : PlaqBound U.toConfig Set.univ t) (ht : 0 ≤ t)
    (hs : a₄ * (L : ℝ) ^ (2 * k) * t ≤ min (1 / 10) (Real.log (1 + r))) (π : Irrep G)
    (C : List (Bond n)) :
    ‖π.character (U.hol (refinePathPow L k C)) - π.character ((averagePow G hr L k U).hol C)‖ ≤
      Real.exp (π.repConst * a₄ * C.length * (L : ℝ) ^ (2 * k) * t) - 1 :=
  (norm_character_hol_sub_character_hol_averagePow_le hr hL hL15 k hU ht
    (hs.trans (LatticeBox.min_log_one_add_le_min hr.pos)) π C).trans
      (by linarith [Real.add_one_le_exp (π.repConst * a₄ * C.length * (L : ℝ) ^ (2 * k) * t)])

end CoarseLoop

end WilsonLoop

end CoreLean
