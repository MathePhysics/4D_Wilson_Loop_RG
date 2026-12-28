module

public import CoreLean.SA2l
public import CoreLean.LAPairCurrent
public import CoreLean.DomainPair1
public import CoreLean.LAFieldCongrLocal
public import CoreLean.LATripleTransport
public import CoreLean.RemCountCubes
public import CoreLean.SecondEntry12
public import CoreLean.PairTerms2

@[expose] public section

/-! # `lem:pair-terms`: the setting, the set `𝔓_X`, and the term of the determinant as a function of the pair

BALABAN_CORE.tex, `lem:pair-terms`: "In the setting of `lem:determinant-polymers`, with its region `Λ` and its number
`κ₁`, let `κ₁ ≥ 2`, `B_r ≥ 1`, and `d := dim 𝔤`. For a polymer `X ⊂ Λ` of `π_{n+1}` let `𝔓_X` be the set of the pairs on
the bonds of `X` which satisfy the conditions (i)–(iii) of `def:pair-space` for scale `n + 1` and the domain `X`, with the
constant `B_r` and with constants `(α₀, α₁, γ₀)` which satisfy `eq:space-admissible`." (ii): "The number `𝖤^d(X)` of
`lem:determinant-polymers` takes the same value at two quadruples on the bonds of `X` which are admissible for `𝔔_{ΓX}`
on `X⁻` and have the same configuration and the same second entry `D^*_𝐔K + D_𝐔ψ + p` at the interior bonds of `X`; so
its value at the quadruple `q₁` of `lem:space-admissible` of a pair of `𝔓_X` is a function `𝖤^d(X; ·)` on `𝔓_X`."

* `Setting`: the step `n → n + 1` with the walk sequence `T = walkSeq S n M_w` of `def:unit-walks`, its Dirichlet domain
  the torus, the constants of the local domains `𝔔_{ΓX}` (`QGamXT`, those of `lem:space-admissible`), the exponent `β_d`,
  and `B_r ≥ 1`. The cubes of `π_{n+1}` are the cells of the side `piSide (M L) n = Ma_{n+1}` of the walk sequence
  (`m = m_M + 1`, `piSide_eq_gridSide`).
* `Rep`: a representative of a pair with the conditions (i)–(iii) of `def:pair-space` at scale `n + 1` on `X`, in the form
  in which `lem:space-admissible` takes them: the real part `U` (with the gauges of the boxes in `BoxGaugeG` form,
  FINDINGS 9 Dec 2026, 15:58), the form `A'` of `𝐔 = e^{ia₀A'}U`, and the forms `(K, ψ, p)` of the second entry with
  `K` a `2`-form; `RepC` adds the constants with `eq:space-admissible`; `space P Z = 𝔓_X`.
* `Rep.q1`: the quadruple `q₁` of `lem:space-admissible`, admissible for `𝔔_{ΓX}` on `X⁻` (`Rep.admissible`, from
  `space_admissible_T`), with the configuration of the pair in `G^c` and `K` a `2`-form (`Rep.vok`), and with the second
  entry of the pair at the interior bonds (`Rep.q1_J`, `q1_current_interior`).
* `cen`: the centres of the cubes of `π_{n+1}` in `X`, the polymer of `eq:determinant-term`; `mem_cen_union`, `fine_cen_union`.
* `EdPair`: `𝖤^d(X; q)`, the value of `𝖤^d(X)` at the quadruple `q₁` of a chosen representative (`0` off `𝔓_X`);
  `Ed_rep_indep`: the values at the quadruples of two representatives agree (`Ed_congr_second`), so that
  `EdPair_eq`: `𝖤^d(X; q)` is the value at the quadruple of every representative.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity RetainedUnit
  RetainedSmallField PairConcrete WalkFamilies RetainedGauge LatticePaths RetainedVariational SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The setting of `lem:pair-terms`** (see the module documentation): the step `n → n + 1` of the sequence `S`, the
walk sequence of `def:unit-walks` with the block size `M_w = L^{m_w}` and its Dirichlet domain `Ω_D`, the constants
of the local domains `𝔔_{ΓX}`, the exponent `β_d` of `def:pair-space`, and `B_r ≥ 1`. -/
structure Setting where
  S : SeqDom
  n : ℕ
  hL : 28 ≤ S.L
  hn : n < S.k
  hΩ : S.Ω (n + 2) = ∅
  mw : ℕ
  RW : ℕ
  hmw : mw ≤ (oldSeq S n).mM
  hMw : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM
  hC : RetainedBaseCells (oldSeq S n) mw
  hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM
  hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R
  /-- the Dirichlet domain, wide for the new sequence -/
  ΩD : Set (Tor (ellT S.L S.mT))
  hWd : S.IsWide ΩD
  hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD
  ccube : ℝ
  cE : ℝ
  cGam : ℝ
  cGam' : ℝ
  γ : ℝ
  β : ℝ
  βd : ℝ
  RX : ℕ
  hcGam' : 0 < cGam'
  hcGam : cGam' ≤ cGam
  hcE : cGam ≤ cE
  hcc : cE ≤ ccube
  hc48 : ccube ≤ 1 / 48
  hγ : 0 < γ
  hβ : 0 < β
  hββ : β ≤ βd
  hβd : βd < 1
  Br : ℝ
  hBr : 1 ≤ Br

namespace Setting

variable (P : Setting)

instance fact_isWide : Fact (P.S.IsWide P.ΩD) := ⟨P.hWd⟩

/-- The walk sequence `T` of the step. -/
abbrev T : SeqDom := walkSeq P.S P.n P.mw P.hmw P.hC

instance fact_isWideT : Fact (P.T.IsWide P.ΩD) := ⟨WalkFamilies.isWide_oldSeq (S := P.S) P.n P.hWd⟩

/-- **The local domains `𝔔_{ΓX}`** of `lem:space-admissible`. -/
abbrev Q (G : GaugeGroup N) : DomFamily (S := P.T) (hM := P.hM) (hR := P.hR) (N := N) :=
  QGamXT (hM := P.hM) (hR := P.hR) (N := N) G P.ccube P.cE P.RX P.cGam P.RW P.n P.cGam' P.γ P.β

/-- The exponent `m` of the cells of `π_{n+1}` in the walk sequence: `piSide m n = L^{m_M + 1}a_n = Ma_{n+1}`. -/
abbrev m : ℕ := P.S.mM + 1

lemma hmn : P.m + P.n ≤ P.T.mT + P.T.k := by
  have h1 := P.S.mM_le
  have h2 := P.hn
  show P.S.mM + 1 + P.n ≤ P.S.mT + P.S.k
  omega

/-- The side of the cubes of `π_{n+1}`. -/
abbrev side : ℝ := piSide (S := P.T) P.m P.n

lemma side_eq : P.side = gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1) := by
  show ((P.S.L ^ (P.S.mM + 1) : ℕ) : ℝ) * sp P.S.L P.S.k P.n = ((P.S.L ^ P.S.mM : ℕ) : ℝ) * sp P.S.L P.S.k (P.n + 1)
  unfold sp
  push_cast
  ring

/-- **The centres of the cubes of `π_{n+1}` in `X`**, the polymer of `eq:determinant-term`. -/
def cen (Z : Set (Tor (ellT P.S.L P.S.mT))) : Finset (Tor (ellT P.S.L P.S.mT)) :=
  ((lat_piSide_finite (S := P.T) P.hmn).subset
    (fun c (hc : c ∈ {c : Tor (ellT P.S.L P.S.mT) | c ∈ Lat (ellT P.S.L P.S.mT) P.side ∧ cell P.side c ⊆ Z}) =>
      hc.1)).toFinset

lemma mem_cen {Z : Set (Tor (ellT P.S.L P.S.mT))} {c : Tor (ellT P.S.L P.S.mT)} :
    c ∈ P.cen Z ↔ c ∈ Lat (ellT P.S.L P.S.mT) P.side ∧ cell P.side c ⊆ Z :=
  Set.Finite.mem_toFinset _

/-- **A union of cubes of `π_{n+1}` is the union of the cubes of its centres.** -/
lemma mem_cen_union {Z : Set (Tor (ellT P.S.L P.S.mT))}
    (hZ : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) Z) {y : Tor (ellT P.S.L P.S.mT)} :
    y ∈ ⋃ c ∈ P.cen Z, cell P.side c ↔ y ∈ Z := by
  rw [← P.side_eq] at hZ
  have h := cubesOf_gridCentres P.S hZ
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact (P.mem_cen.1 hc).2 hxc
  · intro hx
    rw [← h] at hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨c, P.mem_cen.2 ⟨hc.1, hc.2⟩, hxc⟩

/-- The fine sites of the union of the cubes of the centres are those of `X`. -/
lemma fine_cen_union {Z : Set (Tor (ellT P.S.L P.S.mT))}
    (hZ : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) Z) :
    P.T.ef ⁻¹' (⋃ c ∈ P.cen Z, cell P.side c) = fineSet P.S Z :=
  Set.ext fun _ => P.mem_cen_union hZ

/-- The interior bonds of the union of the cubes of the centres are those of `X`. -/
lemma interior_cen {Z : Set (Tor (ellT P.S.L P.S.mT))}
    (hZ : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) Z) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 P.S)}
    (hx : IsInteriorBond P.T (P.T.ef ⁻¹' ⋃ c ∈ P.cen Z, cell P.side c) μ x) :
    IsInteriorBond P.S (fineSet P.S Z) μ x := by
  have m : ∀ y, y ∈ P.T.ef ⁻¹' (⋃ c ∈ P.cen Z, cell P.side c) → y ∈ fineSet P.S Z := fun y hy =>
    (P.mem_cen_union hZ).1 hy
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  refine ⟨⟨m _ h1, m _ h2⟩, fun ν hν => ?_⟩
  obtain ⟨⟨a, b, c, d⟩, ⟨a', b', c', d'⟩⟩ := h3 ν hν
  exact ⟨⟨m _ a, m _ b, m _ c, m _ d⟩, ⟨m _ a', m _ b', m _ c', m _ d'⟩⟩

end Setting

variable (P : Setting)

/-- **A representative of a pair of `𝔓_X`** with the constants `(α₀, α₁, γ₀)`: the conditions (i)–(iii) of
`def:pair-space` at scale `n + 1` on `Z` (see the module documentation). -/
structure Rep (α₀ α₁ γ₀ : ℝ) {Z : Set (Tor (ellT P.S.L P.S.mT))} (q : PairOn (N := N) P.S Z) where
  /-- The real part. -/
  U : SupportedConfig P.S (fineSet P.S Z) N
  /-- The form `A'` of `𝐔 = e^{ia₀A'}U`. -/
  A' : XBonds P.S Z → Mat
  /-- The forms of the second entry. -/
  K : Form2 N (SequenceAverages.N0 P.S)
  ψ : Form0 N (SequenceAverages.N0 P.S)
  p : Form1 N (SequenceAverages.N0 P.S)
  /-- The second entry takes values in `𝔤^c`. -/
  second_mem : ∀ b, q.2 b ∈ G.lieC
  /-- `𝐔 = e^{ia₀A'}U` on the bonds of `X`. -/
  rep : ∀ b, q.1 b = expU ((Complex.I * aC P.S) • A' b) * U b
  /-- (i) `U` is a gauge field. -/
  real_mem : ∀ b, U b ∈ G.carrier
  /-- (i) `|U(∂p) - id| ≤ α₀(a₀/a_{n+1})²`. -/
  real_plaq : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet P.S Z) μ ν x →
    hs ((plaq (supportedConfigValue P.S (fineSet P.S Z) U) μ ν x : Mat) - 1) ≤
      α₀ * (a0 P.S / sp P.S.L P.S.k (P.n + 1)) ^ 2
  /-- (i) The gauges of the boxes. -/
  boxes : ∀ B : CoverGridBox, PairBox P.S Z (P.n + 1) B →
    BoxGaugeG G P.S (supportedConfigValue P.S (fineSet P.S Z) U) (P.n + 1) B
      (boxSide P.S (P.n + 1) B / sp P.S.L P.S.k (P.n + 1) * P.Br * α₀)
  /-- (ii) `A'` takes values in `𝔤^c`. -/
  form_mem : ∀ b, A' b ∈ G.lieC
  /-- (ii) `a_{n+1}‖A'‖_∞ ≤ α₁`. -/
  form_sup : sp P.S.L P.S.k (P.n + 1) * sup1On P.S Z (formValue P.S Z A') ≤ α₁
  /-- (ii) `a_{n+1}²‖∇_UA'‖_∞ ≤ α₁`. -/
  form_grad : sp P.S.L P.S.k (P.n + 1) ^ 2 *
    supGradOn P.S Z (supportedConfigValue P.S (fineSet P.S Z) U) (formValue P.S Z A') ≤ α₁
  /-- (iii) `|𝐔(∂p) - id| ≤ α₀(a₀/a_{n+1})²`. -/
  plaq_bound : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet P.S Z) μ ν x →
    hs ((plaq (pairConfig P.S q) μ ν x : Mat) - 1) ≤ α₀ * (a0 P.S / sp P.S.L P.S.k (P.n + 1)) ^ 2
  /-- (iii) the forms of the second entry, of the size `γ₀`. -/
  div : DivergenceFormsOn P.S hG P.βd Z (supportedConfigValue P.S (fineSet P.S Z) U) (P.n + 1) γ₀
    (formValue P.S Z q.2) K ψ p
  /-- `K` is a `2`-form. -/
  skew : ∀ μ ν x, K ν μ x = -K μ ν x

/-- **A representative with constants which satisfy `eq:space-admissible`.** -/
structure RepC {Z : Set (Tor (ellT P.S.L P.S.mT))} (q : PairOn (N := N) P.S Z) where
  α₀ : ℝ
  α₁ : ℝ
  γ₀ : ℝ
  pos₀ : 0 < α₀
  pos₁ : 0 < α₁
  pos₂ : 0 < γ₀
  adm : 4 * (P.S.L : ℝ) ^ P.S.mM * P.Br * α₀ + 2 * α₁ < P.S.L * P.cGam'
  admγ : 7 * γ₀ < P.γ
  r : Rep hG P α₀ α₁ γ₀ q

/-- **`𝔓_X`**: the pairs on the bonds of `X` with a representative of `RepC`. -/
def space (Z : Set (Tor (ellT P.S.L P.S.mT))) : Set (PairOn (N := N) P.S Z) :=
  {q | Nonempty (RepC hG P q)}

variable {hG P}

/-- **The quadruple `q₁` of `lem:space-admissible`**: the configuration of the pair, the forms `K`, `ψ`, and at the
interior bonds `p + D^*_UK - D^*_𝐔K + D_Uψ - D_𝐔ψ`, `0` at the other bonds. -/
def Rep.q1 {α₀ α₁ γ₀ : ℝ} {Z : Set (Tor (ellT P.S.L P.S.mT))} {q : PairOn (N := N) P.S Z}
    (r : Rep hG P α₀ α₁ γ₀ q) : Quad P.T N :=
  ⟨pairConfig P.S q, r.K, r.ψ, fun μ x =>
    if IsInteriorBond P.S (fineSet P.S Z) μ x then
      r.p μ x + (Ds2 (aC P.S) (supportedConfigValue P.S (fineSet P.S Z) r.U) r.K μ x -
        Ds2 (aC P.S) (pairConfig P.S q) r.K μ x) +
        (D0 (aC P.S) (supportedConfigValue P.S (fineSet P.S Z) r.U) r.ψ μ x -
          D0 (aC P.S) (pairConfig P.S q) r.ψ μ x)
    else 0⟩

/-- **The second entry of `q₁` is that of the pair at the interior bonds** (`q1_current_interior`). -/
lemma Rep.q1_J {α₀ α₁ γ₀ : ℝ} {Z : Set (Tor (ellT P.S.L P.S.mT))} {q : PairOn (N := N) P.S Z}
    (r : Rep hG P α₀ α₁ γ₀ q) (μ : Fin 4) (x : Site (SequenceAverages.N0 P.S))
    (hx : IsInteriorBond P.S (fineSet P.S Z) μ x) : r.q1.J μ x = formValue P.S Z q.2 μ x :=
  q1_current_interior hG P.S q r.U r.K r.ψ r.p r.div μ x hx

/-- **The configuration of `q₁` has its values in `G^c` and `K` is a `2`-form** (`VOk`). -/
lemma Rep.vok (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {α₀ α₁ γ₀ : ℝ} {Z : Set (Tor (ellT P.S.L P.S.mT))} {q : PairOn (N := N) P.S Z} (r : Rep hG P α₀ α₁ γ₀ q) :
    WalkFamilies.VOk G r.q1 := by
  refine ⟨fun μ x => ?_, r.skew⟩
  show supportedConfigValue P.S (fineSet P.S Z) q.1 μ x ∈ G.complexified
  unfold supportedConfigValue
  split_ifs with h
  · rw [r.rep]
    exact G.complexified.mul_mem (expU_aC_mem_complexified hG P.S (r.form_mem _))
      (AverageHolo.carrier_le_complexified G hGc hconn (r.real_mem _))
  · exact G.complexified.one_mem

/-- **`q₁` is admissible for `𝔔_{ΓX}` on `X⁻`** (`lem:space-admissible`, `space_admissible_T`). -/
theorem RepC.admissible {Z : Set (Tor (ellT P.S.L P.S.mT))} (hZΩ : Z ⊆ P.S.Ω (P.n + 1))
    (hZc : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) Z) {q : PairOn (N := N) P.S Z}
    (c : RepC hG P q) : WalkFamilies.Admissible P.hD P.RW (P.Q G) (Xminus P.T Z) c.r.q1 :=
  (space_admissible_T G hG P.S P.n P.hL P.hn P.hΩ P.mw P.RW P.hmw P.hMw P.hC P.hM P.hR P.hD P.ccube P.cE P.cGam
    P.cGam' P.γ P.β P.βd P.RX P.hcGam' P.hcGam P.hcE P.hcc P.hc48 P.hγ P.hβ P.hββ P.hβd Z hZΩ hZc c.α₀ c.α₁ c.γ₀ P.Br
    c.pos₀ c.pos₁ c.pos₂ P.hBr c.adm c.admγ q c.r.U c.r.A' c.r.K c.r.ψ c.r.p c.r.rep c.r.real_mem c.r.boxes
    c.r.form_mem c.r.form_sup c.r.form_grad c.r.div c.r.skew).1

/-- The walks with `X⁺(ω) ⊂ X` have `X(ω) ⊂ X⁻`. -/
lemma walks_sub_Xminus {Z : Set (Tor (ellT P.S.L P.S.mT))}
    (hZc : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) Z) (ω₁ : RWalk P.hD P.RW)
    (h : Xplus P.n ω₁ ⊆ ⋃ c ∈ P.cen Z, cell P.side c) : ω₁.X ⊆ Xminus P.T Z :=
  X_sub_Xminus fun _ hx => (P.mem_cen_union hZc).1 (h hx)

variable (hG P)

/-- **`𝖤^d(X; q)`**: the value of `𝖤^d(X)` at the quadruple `q₁` of a chosen representative of the pair, `0` off
`𝔓_X`. -/
def EdPair {I : Type} (ω : I → RWalk P.hD P.RW) (K : I → Quad P.T N → (LBond P.T → Mat) →L[ℂ] (LBond P.T → Mat))
    (Sset : Finset (LBond P.T)) (Z : Set (Tor (ellT P.S.L P.S.mT))) (q : PairOn (N := N) P.S Z) : ℂ :=
  if h : Nonempty (RepC hG P q) then Ed hG P.hmn ω K Sset (P.cen Z) h.some.r.q1 else 0

variable {hG P}

/-- **`lem:pair-terms`(ii), first statement, at the quadruples of two representatives**: the values of `𝖤^d(X)` at
the quadruples `q₁` of two representatives of a pair agree. -/
theorem Ed_rep_indep (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {I : Type} {ω : I → RWalk P.hD P.RW} {K : I → Quad P.T N → (LBond P.T → Mat) →L[ℂ] (LBond P.T → Mat)}
    (hSE : GridMaps.SEProper (P.Q G) (WalkFamilies.VOk G) ω K) (Sset : Finset (LBond P.T))
    {Z : Set (Tor (ellT P.S.L P.S.mT))} (hZΩ : Z ⊆ P.S.Ω (P.n + 1))
    (hZc : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) Z) {q : PairOn (N := N) P.S Z}
    (c c' : RepC hG P q) : Ed hG P.hmn ω K Sset (P.cen Z) c'.r.q1 = Ed hG P.hmn ω K Sset (P.cen Z) c.r.q1 := by
  refine Ed_congr_second hG P.hmn hSE Sset (P.cen Z) (walks_sub_Xminus hZc) (c.r.vok hGc hconn)
    (c'.r.vok hGc hconn) (c.admissible hZΩ hZc) (c'.admissible hZΩ hZc) rfl fun μ x hx => ?_
  have hx' := P.interior_cen hZc hx
  rw [c'.r.q1_J μ x hx', c.r.q1_J μ x hx']

/-- **`𝖤^d(X; q)` is the value of `𝖤^d(X)` at the quadruple of every representative.** -/
theorem EdPair_eq (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {I : Type} {ω : I → RWalk P.hD P.RW} {K : I → Quad P.T N → (LBond P.T → Mat) →L[ℂ] (LBond P.T → Mat)}
    (hSE : GridMaps.SEProper (P.Q G) (WalkFamilies.VOk G) ω K) (Sset : Finset (LBond P.T))
    {Z : Set (Tor (ellT P.S.L P.S.mT))} (hZΩ : Z ⊆ P.S.Ω (P.n + 1))
    (hZc : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) Z) {q : PairOn (N := N) P.S Z}
    (c : RepC hG P q) : EdPair hG P ω K Sset Z q = Ed hG P.hmn ω K Sset (P.cen Z) c.r.q1 := by
  unfold EdPair
  rw [dif_pos ⟨c⟩]
  exact Ed_rep_indep hGc hconn hSE Sset hZΩ hZc c _

end PairTerms
end CoreLean
