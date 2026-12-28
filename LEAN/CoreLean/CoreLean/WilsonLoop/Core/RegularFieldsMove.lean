module

public import CoreLean.CurrentRemainder
public import CoreLean.WilsonLoop.Core.BondsInEmpty
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.Lattice.ComplexTransport

/-!
# The regular fields under a small move — `lem:current-expansion`, `eq:background-bounds`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) moves a configuration `U` to `e^{ia₀A}U`
(`eq:moved-minimiser`, `thm:background-field`(iii)), with a form `A` bounded in the norm of
`eq:background-bounds`: `a|A| ≤ ρ`, `a²|∇_U A| ≤ ρ` and `a³|D_U^*D_U A| ≤ ρ` in the units of a
spacing `a`.
This file shows that the plaquettes and the current of the moved configuration differ from those
of `U` by `O(ρ)` in the units of `def:regular-fields`, uniformly in the spacings: the regular
fields of a torus are stable under such moves, `𝔘(α) ∋ U ↦ e^{ia₀A}U ∈ 𝔘(α + Cρ)`, with a number
`C` depending on `N` only.

* The plaquettes: `|(e^{ia₀A}U)(∂p) - U(∂p)| ≤ 10ρ(a₀/a)²` (`cor:moved-plaquette`, upstream's
  `CoreLean.MovedPlaquette.moved_plaquette`), the factor `(a₀/a)²` of `def:regular-fields`.
* The current: `J(e^{iaA}U) = J(U) + D_U^*D_U A + 𝐅(U, A)` (`lem:current-expansion`(i)), the
  remainder `𝐅` of upstream's `CoreLean.current_remainder`; the linear term is the bound
  `a³|D_U^*D_U A| ≤ ρ`, and the remainder carries spare factors.

## Main definitions

* `CoreLean.WilsonLoop.MoveBound a₀ U A a ρ`: the form `A` has the size `ρ` at `U` in the units of
  the spacing `a` (the norm of `eq:background-bounds` at one spacing).

* `CoreLean.WilsonLoop.GField.spacingMove V hH w`: the moved configuration `(e^{ia₀𝓗}V)^w`
  (`eq:moved-minimiser`).

## Main statements

* `CoreLean.WilsonLoop.plaqDev_move_le_of_norm_le`: a plaquette of a moved gauge field, from the
  size of the form on the bonds of the plaquette and of its covariant differences at its corner
  only (`cor:moved-plaquette` as upstream states it).
* `CoreLean.WilsonLoop.plaqDev_move_le`, `CoreLean.WilsonLoop.norm_current_move_le`: the plaquettes
  and the current of a moved gauge field.
* `CoreLean.WilsonLoop.restrict_move_mem_regularFields_torus`: **the regular fields of the torus
  sequence of an order `p` are stable under the moves of size `ρ` in the units of `a_p`**,
  `𝔘(α) ∋ U ↦ e^{ia₀A}U ∈ 𝔘(α + Cρ)`.

## References

* Core `cor:moved-plaquette`, `lem:current-expansion`(i),
  `eq:current-remainder`, `eq:background-bounds`, `def:regular-fields`, `thm:background-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open SupportField

/-! ### The size of a move -/

/-- **The size of a move** (Core, `eq:background-bounds` at one spacing): the form `A` has the size
`ρ` at the configuration `U` in the units of the spacing `a`, the differences being those of the
spacing `a₀` of the lattice: `a|A(b)| ≤ ρ`, `a²|(D_{U,μ}A_ν)(x)| ≤ ρ` and
`a³|(D_U^*D_U A)_μ(x)| ≤ ρ` at every bond and site.  On a sequence all of whose sites lie in a
layer of the spacing `a` (the torus sequence of an order `p`, `a = a_p`), a form with
`‖A‖_{∞,*} + ‖D^*DA‖_{∞,(-3)} ≤ ρ` (`eq:background-bounds`) has the size `ρ`, and a form of the
size `ρ` has that norm at most `2ρ`. -/
structure MoveBound (a₀ : ℂ) (U : Config N n) (A : Form1 N n) (a ρ : ℝ) : Prop where
  /-- The values, in the units of `a`. -/
  norm_le : ∀ μ x, a * ‖A μ x‖ ≤ ρ
  /-- The covariant first differences, in the units of `a²`. -/
  norm_Dfw_le : ∀ μ ν x, a ^ 2 * ‖Dfw a₀ U μ (A ν) x‖ ≤ ρ
  /-- The second differences `D_U^*D_U A`, in the units of `a³`. -/
  norm_Ds2_D1_le : ∀ μ x, a ^ 3 * ‖Ds2 a₀ U (D1 a₀ U A) μ x‖ ≤ ρ

/-- The size of a move is monotone in `ρ`. -/
theorem MoveBound.mono {a₀ : ℂ} {U : Config N n} {A : Form1 N n} {a ρ ρ' : ℝ}
    (h : MoveBound a₀ U A a ρ) (hρ : ρ ≤ ρ') : MoveBound a₀ U A a ρ' :=
  ⟨fun μ x ↦ (h.norm_le μ x).trans hρ, fun μ ν x ↦ (h.norm_Dfw_le μ ν x).trans hρ,
    fun μ x ↦ (h.norm_Ds2_D1_le μ x).trans hρ⟩

/-! ### The plaquettes and the current of a moved gauge field -/

section Moved

variable [NeZero N] [NeZero n] {G : GaugeGroup N}

omit [NeZero N] [NeZero n] in
/-- The exponents of a real multiple `a A` of a form with values in `𝔤` lie in `𝔤`. -/
theorem smul_mem_lie_of_forall {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie) (a : ℝ) :
    ∀ μ x, ((a : ℂ) • A) μ x ∈ G.lie :=
  fun μ x ↦ G.smul_mem_lie (hA μ x) a

omit [NeZero N] [NeZero n] in
/-- The gauge field `e^{iaA}V` moved by `aA` is upstream's configuration `e^{iaA}V`
(`CoreLean.expMul`). -/
theorem GField.toConfig_move_smul (V : GField G n) {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie)
    (a : ℝ) : (V.move ((a : ℂ) • A) (smul_mem_lie_of_forall hA a)).toConfig =
      expMul (a : ℂ) A V.toConfig := by
  funext μ x
  change expU (Complex.I • ((a : ℂ) • A) μ x) * _ = _
  rw [Pi.smul_apply, Pi.smul_apply, smul_smul]
  rfl

omit [NeZero N] [NeZero n] in
/-- The gauge field `e^{iaA}V` moved by `aA` is upstream's moved configuration
`CoreLean.MovedPlaquette.move`. -/
theorem GField.toConfig_move_smul_eq_move (V : GField G n) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lie) (a : ℝ) :
    (V.move ((a : ℂ) • A) (smul_mem_lie_of_forall hA a)).toConfig =
      MovedPlaquette.move V.toConfig A a :=
  rfl

/-- **The moved configuration `(e^{ia₀𝓗}V)^w`** (Core, `eq:moved-minimiser`): the move of a field
`V` of the fine lattice by a form `𝓗` with values in `𝔤`, in the units of the fine spacing `a₀`,
followed by the gauge transformation `w`. -/
def GField.spacingMove {S : Scales} (V : GField G S.size) {H : Form1 N S.size}
    (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site S.size → G.carrier) : GField G S.size :=
  (V.move ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)).gauge w

omit [NeZero N] in
/-- A gauge transform of the moved configuration is a moved configuration. -/
theorem GField.gauge_spacingMove {S : Scales} (V : GField G S.size) {H : Form1 N S.size}
    (hH : ∀ μ x, H μ x ∈ G.lie) (w u : Site S.size → G.carrier) :
    (V.spacingMove hH w).gauge u = V.spacingMove hH (u * w) :=
  GField.gauge_gauge _ _ _

omit [NeZero N] in
/-- The moved configuration `(e^{ia₀𝓗}V)^w` on the bonds of a set reads `V` on these bonds only. -/
theorem GField.restrict_spacingMove_congr {S : Scales} {V V' : GField G S.size}
    {W : Finset (Site S.size)} (hV : ∀ b ∈ bondsIn W, V b.1 b.2 = V' b.1 b.2) {H : Form1 N S.size}
    (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site S.size → G.carrier) :
    SupportField.restrict W (V.spacingMove hH w) =
      SupportField.restrict W (V'.spacingMove hH w) := by
  funext b
  simp only [SupportField.restrict, GField.spacingMove, GField.gauge, GField.move, hV b.1 b.2]

/-- **A plaquette of a moved gauge field** (Core, `cor:moved-plaquette`; upstream's
`CoreLean.MovedPlaquette.moved_plaquette`): let `A` be a form with values in `𝔤` whose values on the
four bonds of the plaquette `p = p_{μν}(x)` and whose covariant differences `D_μA_ν`, `D_νA_μ` at
`x` are at most `ρ`, in the units of a spacing `a ≥ a₀`.  If the plaquette `p` of `V` is at most
`α (a₀/a)²`, with `√N α ≤ 1/512` and `ρ ≤ 1/512`, then the plaquette `p` of `e^{ia₀A}V` is at most
`(α + 10ρ)(a₀/a)²`. -/
theorem plaqDev_move_le_of_norm_le (V : GField G n) {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie)
    {a₀ a ρ α : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) {x : Site n} {μ ν : Fin 4}
    (hAμ : a * ‖A μ x‖ ≤ ρ) (hAν : a * ‖A ν x‖ ≤ ρ) (hAν' : a * ‖A ν (x + unit n μ)‖ ≤ ρ)
    (hAμ' : a * ‖A μ (x + unit n ν)‖ ≤ ρ)
    (hDμν : a ^ 2 * ‖Dfw (a₀ : ℂ) V.toConfig μ (A ν) x‖ ≤ ρ)
    (hDνμ : a ^ 2 * ‖Dfw (a₀ : ℂ) V.toConfig ν (A μ) x‖ ≤ ρ)
    (hα : 0 ≤ α) (hp : (plaqDev V (x, μ, ν) : ℝ) ≤ α * (a₀ / a) ^ 2)
    (hαN : Real.sqrt N * α ≤ 1 / 512) (hρc : ρ ≤ 1 / 512) :
    (plaqDev (V.move ((a₀ : ℂ) • A) (smul_mem_lie_of_forall hA a₀)) (x, μ, ν) : ℝ) ≤
      (α + 10 * ρ) * (a₀ / a) ^ 2 := by
  have hρ : 0 ≤ ρ := (mul_nonneg (ha₀.le.trans ha) (norm_nonneg _)).trans hAμ
  have h := MovedPlaquette.moved_plaquette G (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) V.toConfig
    V.isGField_toConfig A μ ν x ha₀ ha hα hρ hp hAμ hAν' hAμ' hAν hDμν hDνμ hαN hρc
  rw [coe_plaqDev, GField.toConfig_move_smul_eq_move V hA a₀]
  rw [coe_plaqDev] at hp
  calc hs (((plaq (MovedPlaquette.move V.toConfig A a₀) μ ν x : GLN) : Mat) - 1)
      ≤ hs (((plaq V.toConfig μ ν x : GLN) : Mat) - 1) +
          hs (((plaq (MovedPlaquette.move V.toConfig A a₀) μ ν x : GLN) : Mat) -
            ((plaq V.toConfig μ ν x : GLN) : Mat)) := by
        refine le_of_eq_of_le (congrArg hs (by abel)) (hs_add_le _ _)
    _ ≤ α * (a₀ / a) ^ 2 + 10 * ρ * (a₀ / a) ^ 2 := add_le_add hp (h.1.trans h.2)
    _ = (α + 10 * ρ) * (a₀ / a) ^ 2 := by ring

/-- **The plaquettes of a moved gauge field** (Core, `cor:moved-plaquette`;
`plaqDev_move_le_of_norm_le` for a bound at all sites): if the form `A` with values in `𝔤` has the
size `ρ` at `V` in the units of a spacing `a ≥ a₀` (`MoveBound`) and the plaquette `p` of `V` is at
most `α (a₀/a)²`, with `√N α ≤ 1/512` and `ρ ≤ 1/512`, then the plaquette `p` of `e^{ia₀A}V` is at
most `(α + 10ρ)(a₀/a)²`. -/
theorem plaqDev_move_le (V : GField G n) {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie)
    {a₀ a ρ α : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hAρ : MoveBound (a₀ : ℂ) V.toConfig A a ρ)
    (hα : 0 ≤ α) (p : Site n × Fin 4 × Fin 4)
    (hp : (plaqDev V p : ℝ) ≤ α * (a₀ / a) ^ 2) (hαN : Real.sqrt N * α ≤ 1 / 512)
    (hρc : ρ ≤ 1 / 512) :
    (plaqDev (V.move ((a₀ : ℂ) • A) (smul_mem_lie_of_forall hA a₀)) p : ℝ) ≤
      (α + 10 * ρ) * (a₀ / a) ^ 2 :=
  plaqDev_move_le_of_norm_le V hA ha₀ ha (hAρ.norm_le _ _) (hAρ.norm_le _ _) (hAρ.norm_le _ _)
    (hAρ.norm_le _ _) (hAρ.norm_Dfw_le _ _ _) (hAρ.norm_Dfw_le _ _ _) hα hp hαN hρc

/-- **The current of a moved gauge field** (Core, `lem:current-expansion`(i),
`eq:current-remainder`; upstream's `CoreLean.current_remainder`, of which
`CoreLean.RetainedSmallField.moved_current_bound` is the form in upstream's block norms): for a
group `G ⊆ G^c`, if the values of `A` are at most `m₀`, its covariant first differences at most
`m₁`, the plaquettes of `V` at most `h ≤ c₆ = (48√N)⁻¹` and `am₀ ≤ c₆`, then at every bond
`|J(e^{iaA}V)| ≤ |J(V)| + |D_V^*D_V A| + C₈((m₀ + am₁)(m₁ + a⁻²h) + m₀³)`, `C₈ = 512N`. -/
theorem norm_current_move_le (hGc : G.carrier ≤ G.complexified) (hG : G.LieInput)
    (V : GField G n) {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie) {a : ℝ} (ha : 0 < a)
    (μ : Fin 4) (x : Site n) {m₀ m₁ h : ℝ} (hm₀ : ∀ μ x, ‖A μ x‖ ≤ m₀)
    (hm₁ : ∀ μ ν x, ‖Dfw (a : ℂ) V.toConfig μ (A ν) x‖ ≤ m₁)
    (hP : ∀ p, (plaqDev V p : ℝ) ≤ h) (hh : h ≤ 1 / (48 * Real.sqrt N))
    (hm : a * m₀ ≤ 1 / (48 * Real.sqrt N)) :
    ‖current (a : ℂ) hG (V.move ((a : ℂ) • A) (smul_mem_lie_of_forall hA a)).toConfig μ x‖ ≤
      ‖current (a : ℂ) hG V.toConfig μ x‖ + ‖Ds2 (a : ℂ) V.toConfig (D1 (a : ℂ) V.toConfig A) μ x‖ +
        512 * N * ((m₀ + a * m₁) * (m₁ + a⁻¹ ^ 2 * h) + m₀ ^ 3) := by
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hm₀0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm₀ μ x)
  have hm₁0 : 0 ≤ m₁ := (norm_nonneg _).trans (hm₁ μ μ x)
  have hAd : ∀ (W : G.carrier) (Z : Mat), ‖Ad (W : GLN) Z‖ ≤ 2 * ‖Z‖ := fun W Z ↦ by
    rw [G.opNorm_Ad W.2 Z]; linarith [norm_nonneg Z]
  have h := current_remainder (a : ℂ) hG (Complex.ofReal_ne_zero.2 ha.ne') V.toConfig
    (fun μ x ↦ hGc (V μ x).2) A (fun μ x ↦ GaugeGroup.lie_subset_lieC (hA μ x)) μ x hm₀0 hm₁0 hh
    (by rwa [hna]) (fun ν _ y _ ↦ by simpa only [coe_plaqDev] using hP (y, ν, μ))
    (fun ν _ y _ ↦ ⟨hm₀ ν y, hm₀ μ y, hm₀ μ _, hm₀ ν _⟩)
    (fun ν _ y _ Z ↦ ⟨hAd (V ν y) Z, hAd (V μ y) Z⟩)
    (fun ν _ Z ↦ hAd (V.val ⟨x, ν, false⟩) Z)
    (fun ν _ y _ ↦ ⟨hm₁ ν μ y, hm₁ μ ν y⟩) (fun ν _ ↦ hm₁ ν ν _)
  rw [hna] at h
  rw [GField.toConfig_move_smul V hA a]
  have e : current (a : ℂ) hG (expMul (a : ℂ) A V.toConfig) μ x =
      current (a : ℂ) hG V.toConfig μ x + Ds2 (a : ℂ) V.toConfig (D1 (a : ℂ) V.toConfig A) μ x +
        (current (a : ℂ) hG (expMul (a : ℂ) A V.toConfig) μ x - current (a : ℂ) hG V.toConfig μ x -
          Ds2 (a : ℂ) V.toConfig (D1 (a : ℂ) V.toConfig A) μ x) := by
    abel
  rw [e]
  exact norm_add₃_le.trans (add_le_add le_rfl h)

end Moved

/-! ### The regular fields of a torus under a move -/

section Torus

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

omit [NeZero N] in
/-- The values of a form of size `ρ` in the units of `a` are at most `ρ/a`. -/
theorem MoveBound.norm_le_div {a₀ : ℂ} {U : Config N n} {A : Form1 N n} {a ρ : ℝ}
    (h : MoveBound a₀ U A a ρ) (ha : 0 < a) (μ : Fin 4) (x : Site n) : ‖A μ x‖ ≤ ρ / a :=
  (le_div_iff₀' ha).2 (h.norm_le μ x)

omit [NeZero N] in
/-- The covariant first differences of a form of size `ρ` in the units of `a` are at most
`ρ/a²`. -/
theorem MoveBound.norm_Dfw_le_div {a₀ : ℂ} {U : Config N n} {A : Form1 N n} {a ρ : ℝ}
    (h : MoveBound a₀ U A a ρ) (ha : 0 < a) (μ ν : Fin 4) (x : Site n) :
    ‖Dfw a₀ U μ (A ν) x‖ ≤ ρ / a ^ 2 :=
  (le_div_iff₀' (pow_pos ha 2)).2 (h.norm_Dfw_le μ ν x)

omit [NeZero N] in
/-- The size of a move is nonnegative. -/
theorem MoveBound.nonneg [NeZero n] {a₀ : ℂ} {U : Config N n} {A : Form1 N n} {a ρ : ℝ}
    (h : MoveBound a₀ U A a ρ) (ha : 0 < a) : 0 ≤ ρ :=
  (mul_nonneg ha.le (norm_nonneg _)).trans (h.norm_le 0 0)

/-- **The regular fields of a torus are stable under the small moves** (Core, `def:regular-fields`,
`cor:moved-plaquette`, `lem:current-expansion`(i); the step from `eq:background-bounds` to the
regularity of `U(B)` in the proof of `thm:background-field`): on the torus sequence of an order
`p`, if `V ∈ 𝔘(α)` and the form `A` with values in `𝔤` has the size `ρ` at `V` in the units of
`a_p` (`MoveBound`), with `α, ρ ≤ (512√N)⁻¹`, then the moved field `e^{ia₀A}V` lies in
`𝔘(α + (10 + 512N)ρ)`.

The number `10 + 512N` does not depend on the scales.  At the level `p` the plaquettes move by
`10ρ(a₀/a_p)²` (`plaqDev_move_le`, `cor:moved-plaquette`), and the current by
`|D_V^*D_V A| ≤ ρ a_p⁻³` and a remainder `512Nρ a_p⁻³` (`norm_current_move_le`); these bounds
hold at every level `j ≤ p`, since `a_j ≤ a_p`.  The group is assumed in its complexification, as
upstream's `CoreLean.current_remainder` asks (`GaugeGroup.carrier_le_complexified` for a compact
connected group). -/
theorem restrict_move_mem_regularFields_torus (hGc : G.carrier ≤ G.complexified)
    (hG : G.LieInput) {p : ℕ} {hp : p ≤ S.k} {V : GField G S.size} {α ρ : ℝ}
    (hV : restrict Finset.univ V ∈ regularFields (DomainSeq.torus S e he R p hp) Finset.univ hG α)
    {A : Form1 N S.size} (hA : ∀ μ x, A μ x ∈ G.lie)
    (hAρ : MoveBound (S.spacing 0 : ℂ) V.toConfig A (S.spacing p) ρ) (hα : 0 ≤ α)
    (hαc : α ≤ 1 / (512 * Real.sqrt N)) (hρc : ρ ≤ 1 / (512 * Real.sqrt N)) :
    restrict Finset.univ (V.move ((S.spacing 0 : ℂ) • A) (smul_mem_lie_of_forall hA _)) ∈
      regularFields (DomainSeq.torus S e he R p hp) Finset.univ hG (α + (10 + 512 * N) * ρ) := by
  set a₀ := S.spacing 0
  set a := S.spacing p
  have ha₀ : 0 < a₀ := S.spacing_pos 0
  have ha : 0 < a := S.spacing_pos p
  have ha₀a : a₀ ≤ a := S.spacing_monotone (Nat.zero_le p)
  set t := a₀ / a with ht_def
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one ha).2 ha₀a
  have hρ0 : 0 ≤ ρ := hAρ.nonneg ha
  have hsN : 1 ≤ Real.sqrt N :=
    Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have hκ : 1 / (512 * Real.sqrt N) ≤ 1 / 512 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hκ48 : 1 / (512 * Real.sqrt N) ≤ 1 / (48 * Real.sqrt N) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hαN : Real.sqrt N * α ≤ 1 / 512 := by
    rw [le_div_iff₀ (by positivity)] at hαc
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hm₀ := hAρ.norm_le_div ha
  have hm₁ := hAρ.norm_Dfw_le_div ha
  simp only [regularFields, Set.mem_ofPred_eq, SupportField.extend_restrict_univ] at hV ⊢
  obtain ⟨hP, hJ⟩ := hV
  -- the plaquettes of `V` are at most `α (a₀/a_p)²`
  have hPV : ∀ q, (plaqDev V q : ℝ) ≤ α * t ^ 2 := fun ⟨x, μ, ν⟩ ↦
    plaqDev_le_of_forall_mem_plaquettesIn (D := Finset.univ) (by positivity)
      (fun q hq ↦ hP p hp q (by rwa [DomainSeq.torus_Ω_of_le le_rfl, Finset.inter_univ]))
      (Finset.subset_univ _)
  -- the plaquettes of the moved field are at most `(α + 10ρ)(a₀/a_p)²`
  have hPp := fun q ↦ plaqDev_move_le V hA ha₀ ha₀a hAρ hα q (hPV q) hαN (hρc.trans hκ)
  have hN : (0 : ℝ) ≤ 512 * N := by positivity
  refine ⟨fun j hj q hq ↦ ?_, fun j hj b hb hbj ↦ ?_⟩
  · rcases le_or_gt j p with hjp | hjp
    swap
    · simp [DomainSeq.torus_Ω_of_lt hjp, plaquettesIn_empty] at hq
    have htj2 : t ^ 2 ≤ (a₀ / S.spacing j) ^ 2 := pow_le_pow_left₀ ht0
      (div_le_div_of_nonneg_left ha₀.le (S.spacing_pos j) (S.spacing_monotone hjp)) 2
    refine (hPp q).trans (mul_le_mul (by nlinarith) htj2 (sq_nonneg t) (by positivity))
  · rcases le_or_gt j p with hjp | hjp
    swap
    · simp [DomainSeq.torus_Ω_of_lt hjp, bondsIn_empty] at hbj
    have haj : 0 < S.spacing j := S.spacing_pos j
    have haj3 : S.spacing j ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ haj.le (S.spacing_monotone hjp) 3
    have hρj : ρ / a ^ 3 ≤ ρ / S.spacing j ^ 3 :=
      div_le_div_of_nonneg_left hρ0 (pow_pos haj 3) haj3
    have hat : a₀ * (ρ / a) = t * ρ := by rw [ht_def]; ring
    have h := norm_current_move_le hGc hG V hA ha₀ b.1 b.2 hm₀ hm₁ hPV
      ((mul_le_of_le_one_right hα (pow_le_one₀ ht0 ht1)).trans (hαc.trans hκ48))
      (by rw [hat]; exact (mul_le_of_le_one_left hρ0 ht1).trans (hρc.trans hκ48))
    have hJV := hJ j hj b hb hbj
    have hDs : ‖Ds2 (a₀ : ℂ) V.toConfig (D1 (a₀ : ℂ) V.toConfig A) b.1 b.2‖ ≤ ρ / a ^ 3 :=
      (le_div_iff₀' (pow_pos ha 3)).2 (hAρ.norm_Ds2_D1_le b.1 b.2)
    -- the remainder of the current is at most `ρ a_p⁻³`
    have hR : (ρ / a + a₀ * (ρ / a ^ 2)) * (ρ / a ^ 2 + a₀⁻¹ ^ 2 * (α * t ^ 2)) +
        (ρ / a) ^ 3 ≤ ρ / a ^ 3 := by
      have e : (ρ / a + a₀ * (ρ / a ^ 2)) * (ρ / a ^ 2 + a₀⁻¹ ^ 2 * (α * t ^ 2)) +
          (ρ / a) ^ 3 = ρ / a ^ 3 * ((1 + t) * (ρ + α) + ρ ^ 2) := by
        rw [ht_def]; field_simp
      rw [e]
      refine mul_le_of_le_one_right (by positivity) ?_
      have : ρ ≤ 1 / 512 := hρc.trans hκ
      have : α ≤ 1 / 512 := hαc.trans hκ
      nlinarith
    have hR' := mul_le_mul_of_nonneg_left (hR.trans hρj) hN
    have e : (α + (10 + 512 * N) * ρ) / S.spacing j ^ 3 =
        α / S.spacing j ^ 3 + 10 * (ρ / S.spacing j ^ 3) + 512 * N * (ρ / S.spacing j ^ 3) := by
      ring
    rw [e]
    have : 0 ≤ ρ / S.spacing j ^ 3 := by positivity
    linarith

end Torus

end WilsonLoop

end CoreLean
