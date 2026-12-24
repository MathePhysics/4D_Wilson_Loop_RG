module

public import CoreLean.UnitLatticeStatements
public import CoreLean.WalkScalarDirichlet
public import CoreLean.RetainedRegularPairSetting

@[expose] public section

/-! # `def:walk-expansion`: walks with radii, local domains, and families of walk terms

BALABAN_CORE.tex (`2c432bb53cdf`, l. 9715–9733), in the setting of `def:parameter-operators`(i): the old sequence `S`
regarded with the block size `M_w = L^{m_M}` (the cubes of `𝒟` of the formalised `thm:walks`,
`(WalkBridge.toScales S hM hR).Idx` with `InD` for the Dirichlet domain), the radii `r ≤ R_W`.

* `Quad`: a quadruple `(𝐔, K, ψ, p)` on `T^{(0)}`, the second entry `𝐉 = D^*_𝐔K + D_𝐔ψ + p` (`def:pair-setting`(S6));
  a pair is the quadruple `(𝐔, 0, 0, 𝐉)`;
* `RWalk`: a walk `((□₀, r₀), …, (□_m, r_m))`, consecutive `□̃^{r+4}` intersecting; `RWalk.X` = `X(ω)`, `RWalk.dist` =
  `d_ω` (`lem:parameter-walks`);
* `LocalDomains`, `Admissible`;
* `IsWalkFamily` ((W1)–(W3)) and `IsWalkExpansion` ((W4)), for operators between two kinds of objects, each kind
  given by its block norm, its restriction to a set of sites, and the action of gauge transformations. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Defs

/-- **A quadruple on `T^{(0)}`** (`def:pair-setting`(S6)): a configuration and the second entry in divergence form. -/
structure Quad (S : SeqDom) (N : ℕ) where
  U : Config N (SequenceAverages.N0 S)
  K : Form2 N (SequenceAverages.N0 S)
  ψ : Form0 N (SequenceAverages.N0 S)
  p : Form1 N (SequenceAverages.N0 S)

variable {S : SeqDom}

/-- The second entry `𝐉 = D^*_𝐔K + D_𝐔ψ + p` of a quadruple. -/
def Quad.J (Φ : Quad S N) : Form1 N (SequenceAverages.N0 S) :=
  Ds2 (PairConcrete.aC S) Φ.U Φ.K + D0 (PairConcrete.aC S) Φ.U Φ.ψ + Φ.p

/-- The quadruple of a pair `(𝐔, 𝐉)`. -/
def Quad.ofPair (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) : Quad S N :=
  ⟨U, 0, 0, J⟩

/-- Two quadruples agree on the bonds, the plaquettes, and the sites of a set `X` of sites. -/
def Quad.EqOn (Φ Φ' : Quad S N) (X : Set (Site (SequenceAverages.N0 S))) : Prop :=
  (∀ x, x ∈ X → Φ.ψ x = Φ'.ψ x) ∧
  (∀ μ x, x ∈ X → x + unit _ μ ∈ X → Φ.U μ x = Φ'.U μ x ∧ Φ.p μ x = Φ'.p μ x) ∧
  (∀ μ ν x, x ∈ X → x + unit _ μ ∈ X → x + unit _ ν ∈ X → x + unit _ μ + unit _ ν ∈ X → Φ.K μ ν x = Φ'.K μ ν x)

/-- **The gauge transform** `(𝐔^u, Ad_uK, Ad_uψ, Ad_up)` of a quadruple by a (complex) gauge transformation. -/
def Quad.gauge (Φ : Quad S N) (u : Site (SequenceAverages.N0 S) → GLN) : Quad S N :=
  ⟨Φ.U.gauge u, fun μ ν x => Ad (u x) (Φ.K μ ν x), fun x => Ad (u x) (Φ.ψ x), RelativeAverage.AdF u Φ.p⟩

/-- The quadruple with the configuration `e^{ia₀A'}U` and the second entry `(K, ψ, p)`. -/
def Quad.move (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) : Quad S N :=
  ⟨AverageHolo.moveC U (((SequenceAverages.a0 S : ℝ) : ℂ) • v.1), v.2.1, v.2.2.1, v.2.2.2⟩

variable (S) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)

/-- The cubes of the walks (formed with the block size `M_w = L^{m_M}` of `S`). -/
abbrev Cube := (WalkBridge.toScales S hM hR).Idx

variable {S hM hR}

/-- **The cube `□̃^r`** of a cube `□` of `𝒟` (side `(2 + 2r)M_wa_j`, `def:walk-cubes`(i)). -/
def enl (q : Cube S hM hR) (r : ℕ) : Set (Site (SequenceAverages.N0 S)) :=
  tcube S q.1 (cubeC hM hR (q := q)) r

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (RW : ℕ)

/-- **A walk** (`def:walk-expansion`): a nonempty sequence of cubes of `𝒟` (of the Dirichlet domain) with radii
`r ≤ R_W`, consecutive cubes `□̃^{r+4}` intersecting. -/
structure RWalk where
  cubes : List (Cube S hM hR × ℕ)
  ne : cubes ≠ []
  mem : ∀ c ∈ cubes, (toDomainsDirichlet S hM hR hD).InD c.1 ∧ c.2 ≤ RW
  chain : cubes.IsChain fun a b => (enl a.1 (a.2 + 4) ∩ enl b.1 (b.2 + 4)).Nonempty

variable {hD RW}

/-- The first cube of a walk, with its radius. -/
def RWalk.first (ω : RWalk hD RW) : Cube S hM hR × ℕ := ω.cubes.head ω.ne

/-- The last cube of a walk, with its radius. -/
def RWalk.last (ω : RWalk hD RW) : Cube S hM hR × ℕ := ω.cubes.getLast ω.ne

/-- A walk is determined by its cubes. -/
lemma RWalk.ext_cubes {ω ω' : RWalk hD RW} (h : ω.cubes = ω'.cubes) : ω = ω' := by
  cases ω
  cases ω'
  simp only at h
  subst h
  rfl

/-- **`X(ω)`** = `⋃_l □̃_l^{r_l + 9}`. -/
def RWalk.X (ω : RWalk hD RW) : Set (Site (SequenceAverages.N0 S)) := ⋃ c ∈ ω.cubes, enl c.1 (c.2 + 9)

/-- **`d_ω(y, y')`** (`lem:parameter-walks`): the infimum of `d(y, z₀) + d(z₀, z₁) + ⋯ + d(z_m, y')` over the sites
`z_l ∈ □̃_l^{r_l+9}`, with the weighted distance of the sequence. -/
def RWalk.dist (ω : RWalk hD RW) (y y' : Site (SequenceAverages.N0 S)) : ℝ :=
  sInf {d | ∃ z : Fin ω.cubes.length → Site (SequenceAverages.N0 S),
    (∀ l, z l ∈ enl (ω.cubes.get l).1 ((ω.cubes.get l).2 + 9)) ∧
    ∃ hl : 0 < ω.cubes.length,
      d = S.dF y (z ⟨0, hl⟩) + (∑ l : Fin (ω.cubes.length - 1),
        S.dF (z ⟨l, by omega⟩) (z ⟨l + 1, by omega⟩)) + S.dF (z ⟨ω.cubes.length - 1, by omega⟩) y'}

variable (hD RW)

/-- A family of sets `𝔔(□, r)` of quadruples, for the cubes `□` and the radii `r`. -/
abbrev DomFamily := Cube S hM hR → ℕ → Set (Quad S N)

/-- The entries `(A', K, ψ, p)` of a quadruple with values in `𝔤^c` (the pairs of `def:pair-setting` have their
moved field and their second entry in `𝔤^c`). -/
def LieCQuad (G : GaugeGroup N)
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) : Prop :=
  (∀ μ x, v.1 μ x ∈ G.lieC) ∧ (∀ μ ν x, v.2.1 μ ν x ∈ G.lieC) ∧ (∀ x, v.2.2.1 x ∈ G.lieC) ∧
    ∀ μ x, v.2.2.2 μ x ∈ G.lieC

/-- **A family of local domains** (`def:walk-expansion`): the sets `𝔔(□, r)` are sets of quadruples on `□̃^{r+9}`
(membership depends on the quadruple on `□̃^{r+9}` only), open in `(A', K, ψ, p)` (with values in `𝔤^c`, as the
pairs of the core) for every gauge field `U`. -/
def IsLocalDomains (G : GaugeGroup N) (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) : Prop :=
  (∀ q r Φ Φ', Φ.EqOn Φ' (enl q (r + 9)) → (Φ ∈ 𝔔 q r ↔ Φ' ∈ 𝔔 q r)) ∧
  ∀ q r (U : Config N (SequenceAverages.N0 S)) v, LieCQuad G v → Quad.move U v ∈ 𝔔 q r →
    ∀ᶠ v' in nhds v, LieCQuad G v' → Quad.move U v' ∈ 𝔔 q r

/-- **Admissibility** for `𝔔` of a quadruple on a set `Y` (`def:walk-expansion`). -/
def Admissible (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (Y : Set (Site (SequenceAverages.N0 S)))
    (Φ : Quad S N) : Prop :=
  ∀ q r, (toDomainsDirichlet S hM hR hD).InD q → r ≤ RW → enl q (r + 9) ⊆ Y → Φ ∈ 𝔔 q r

variable {hD RW}

/-- The points of `𝐁` (the determining set of the sequence) in a set of sites. -/
def BIn (Y : Set (Site (SequenceAverages.N0 S))) : Set (WalkLocal.Bp S) := {y | y.1 ∈ Y}

/-- **A kind of objects** of the block norms: a space with its block norm at the points of `𝐁` at a configuration
(the field norm `N_y` of `def:block-bounds`(ii) is formed with the transports and the covariant gradient of the
configuration), its restriction to a set of sites, and the action of gauge transformations. -/
structure ObjKind (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  blk : Config N (SequenceAverages.N0 S) → E → WalkLocal.Bp S → ℝ
  rest : Set (Site (SequenceAverages.N0 S)) → E → E
  act : (Site (SequenceAverages.N0 S) → GLN) → E → E

open Classical in
/-- **A family of walk terms** on `𝔔` with the constants `(B, p, δ)` (`def:walk-expansion` (W1)–(W3)), from objects of
the kind `κ₁` to objects of the kind `κ₂`: operators `K_ι` at the quadruples, walks `ω(ι)`, numbers `b_ι ≥ 0`. The
covariance (W2) is under the complex gauge transformations of the core (l. 269: maps into `G^c`) which map an
admissible quadruple to an admissible one. -/
structure IsWalkFamily (G : GaugeGroup N) {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (κ₁ : ObjKind (S := S) E₁) (κ₂ : ObjKind (S := S) E₂)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (B : ℝ) (p : ℤ) (δ : ℝ) {I : Type*} (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E₁ →L[ℂ] E₂) :
    Prop where
  b_nonneg : ∀ ι, 0 ≤ b ι
  /-- (W1) the input is read on the last cube -/
  reads_last : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ f,
    K ι Φ f = K ι Φ (κ₁.rest (enl (ω ι).last.1 ((ω ι).last.2 + 4)) f)
  /-- (W1) the output vanishes off the first cube -/
  vanishes_first : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ f (y : WalkLocal.Bp S),
    y.1 ∉ enl (ω ι).first.1 ((ω ι).first.2 + 4) → κ₂.blk Φ.U (K ι Φ f) y = 0
  /-- (W1) `eq:walk-expansion-term`, the block norms at the configuration of the quadruple -/
  bound : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ f (y : WalkLocal.Bp S),
    y.1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4) →
    κ₂.blk Φ.U (K ι Φ f) y ≤ b ι * WalkLocal.vectorBlockSpacing S y.1 ^ p *
      ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
        Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y'
  /-- (W2) the term depends on the quadruple on `X(ω)` only -/
  local_quad : ∀ ι Φ Φ', Φ.EqOn Φ' (ω ι).X → K ι Φ = K ι Φ'
  /-- (W2) holomorphy in the `𝔤^c`-valued `(A', K, ψ, p)` at a fixed gauge field (the core's, l. 9726: the pairs have
  their entries in `𝔤^c`, and the local domains are open among these only, `IsLocalDomains`): along every
  complex-linear family `w ↦ v + φw` of `𝔤^c`-valued entries -/
  holo : ∀ ι (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
    (∀ w, LieCQuad G (v + φ w)) → Admissible hD RW 𝔔 (ω ι).X (Quad.move U v) →
      AnalyticAt ℂ (fun w => K ι (Quad.move U (v + φ w))) 0
  /-- (W2) covariance under the complex gauge transformations mapping an admissible quadruple to an admissible one -/
  covariant : ∀ ι Φ (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.complexified) →
    Admissible hD RW 𝔔 (ω ι).X Φ → Admissible hD RW 𝔔 (ω ι).X (Φ.gauge u) → ∀ f,
      K ι (Φ.gauge u) (κ₁.act u f) = κ₂.act u (K ι Φ f)
  /-- (W3) `eq:walk-expansion-majorant` -/
  majorant : ∀ (q : Cube S hM hR) (r : ℕ) (s : Finset I), (∀ ι ∈ s, (ω ι).first = (q, r)) → ∑ ι ∈ s, b ι ≤ B

/-- **An expansion into walks** of an operator `K` at a quadruple on `T^{(0)}` (`def:walk-expansion` (W4)):
`K = Σ_ι K_ι` there, the series converging (it converges absolutely in the block norms by (W1), (W3)). -/
def IsWalkExpansion {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {I : Type*} (K : I → Quad S N → E₁ →L[ℂ] E₂) (Φ : Quad S N) (Kop : E₁ →L[ℂ] E₂) : Prop :=
  ∀ f, HasSum (fun ι => K ι Φ f) (Kop f)

/-- **Holomorphy in all matrix-valued directions gives (W2)**: the composition with `w ↦ v + φw`. -/
lemma holo_of_analyticAt {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {F : Quad S N → E₂}
    {U : Config N (SequenceAverages.N0 S)}
    {v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)}
    (h : AnalyticAt ℂ (fun v' => F (Quad.move U v')) v) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) :
    AnalyticAt ℂ (fun w => F (Quad.move U (v + φ w))) 0 := by
  have h2 : AnalyticAt ℂ (fun w : W => v + φ w) 0 := analyticAt_const.add (φ.analyticAt 0)
  have h1 : AnalyticAt ℂ (fun v' => F (Quad.move U v')) ((fun w : W => v + φ w) 0) := by simpa using h
  exact AnalyticAt.comp (g := fun v' => F (Quad.move U v')) (f := fun w : W => v + φ w) h1 h2

end Defs

end WalkFamilies
end CoreLean

end
