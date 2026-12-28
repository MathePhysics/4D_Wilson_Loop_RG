module

public import CoreLean.BGA7
public import CoreLean.CubeAsm3
public import CoreLean.CubeAsm6
public import CoreLean.ParamLocR
public import CoreLean.LACubeSplit

@[expose] public section

/-! # The setting of `lem:cube-terms` for a cube constituent

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "the restriction of the pair
to `□₀` is a representative of the set of Definition `def:cube-gauge` for the cubes at scale `l − 1` […], and in both
its configuration is `e^{ia₀𝔥}` in the covariant gauge of the cube. […] The hypotheses of Lemma `lem:cube-terms`, for
the cubes at scale `l − 1` and every scale `j ≤ l − 1 − N_t`, hold".

`CubeTermsData`: the data and the hypotheses of `lem:cube-terms` for one cube `k` at scale `m` (`l = m + 1`) which do
not depend on the scale `j` of the terms: the setting, the function `ζ` (`CubeZetaHyp`), the gauge `g` of the cube, the
representative `(U, J, A')` with its gauge form `𝔥 = g.h` and the field `𝓗` with `eq:cube-field` at `η`.
`cube_terms_box_bound`: the bound `eq:cube-box-term` of `cube_terms_i` read through the data. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The setting of `lem:cube-terms` for one cube**, with the number `c₀` of `cube_terms_i`. -/
structure CubeTermsData {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (c₀ : ℝ) where
  S : SeqDom
  Q : PairSetting hG S
  hSL : S.L = R₀.L
  hSame : Q.P.SameNumbers P₀
  hϱ : Q.P.ϱ ≤ Q.layer.ϱb
  hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM
  hβd : Q.βd ≤ Q.P.βb
  h10 : 10 * S.L ^ S.mM < S.L ^ S.mT
  hM6 : 6 ≤ S.L ^ S.mM
  m : ℕ
  hm : m + 1 ≤ S.k
  hm1 : 1 ≤ m
  k : Fin 4 → Fin (stepQ S m)
  c : CubeChart Q m hm k
  cζ : ℝ
  ζ : Site (SequenceAverages.N0 S) → ℝ
  hζ : CubeZetaHyp S m k cζ ζ
  α₀' : ℝ
  α₁' : ℝ
  hα₀' : 0 ≤ α₀'
  hα₁' : 0 ≤ α₁'
  hsm : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀
  C₁₇ : ℝ
  g : CubeGauge Q m hm k α₀' α₁' (baseSite S m k)
  hgw : ∀ q U A', g.w q U A' = c.w q U
  hC₁₇ : 0 ≤ C₁₇
  h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1
  hdec : ∀ q U A', CubePairRep Q (m + 1) hm (cube0 S m k) α₀' α₁' q U A' →
    ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
      ∀ x ∈ fineSet S (cube0 S m k), g.w q U A' x = wr x * wc x ∧
        ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))
  U : SupportedConfig S (fineSet S (cube0 S m k)) N
  J : XBonds S (cube0 S m k) → Mat
  A' : XBonds S (cube0 S m k) → Mat
  hq : CubePairRep Q (m + 1) hm (cube0 S m k) α₀' α₁' (cubeMkPair m k A' U J) U A'
  hh1 : sp S.L S.k (m + 1) * sup1On S (cube4 S m k) (g.h (cubeMkPair m k A' U J) U A') ≤
    C₁₇ * (S.L : ℝ) ^ S.mM * α₀'
  hh2 : sp S.L S.k (m + 1) ^ 2 * supGradOn S (cube4 S m k) (fun _ _ => 1) (g.h (cubeMkPair m k A' U J) U A') ≤
    C₁₇ * (S.L : ℝ) ^ S.mM * α₀'
  hh3 : sp S.L S.k (m + 1) ^ 2 * holderGradOn S (cube4 S m k) (m + 1) (fun _ _ => 1) Q.βd
    (g.h (cubeMkPair m k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀'
  hland : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k)) (fun _ _ => 1)
    (fun _ => 1) (g.h (cubeMkPair m k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀'
  hgauge : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k)) μ →
    (pairConfig S (cubeMkPair m k A' U J)).gauge (cubeTheta g (cubeMkPair m k A' U J) U A') μ x =
      expU ((Complex.I * aC S) • g.h (cubeMkPair m k A' U J) U A' μ x)
  H : Form1 N (SequenceAverages.N0 S)
  η : ℝ
  hη : 0 < η
  hHl : ∀ μ x, H μ x ∈ G.lieC
  hH : FieldBounds S (cube4 S m k) m (pairConfig S (cubeMkPair m k A' U J)) Q.βd η H

namespace CubeTermsData

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {c₀ : ℝ}

/-- The gauge form `𝔥` of the cube at the representative. -/
def h (D : CubeTermsData hG R₀ P₀ c₀) : Form1 N (SequenceAverages.N0 D.S) :=
  D.g.h (cubeMkPair D.m D.k D.A' D.U D.J) D.U D.A'

/-- The transformation `Θ` of the covariant gauge of the cube at the representative. -/
def Θ (D : CubeTermsData hG R₀ P₀ c₀) : Site (SequenceAverages.N0 D.S) → Matˣ :=
  cubeTheta D.g (cubeMkPair D.m D.k D.A' D.U D.J) D.U D.A'

/-- `γ₀ = C₁₇Ma'₀`, the bound of `a_{m+1}‖𝔥‖` (`eq:cube-gauge`). -/
def γ₀ (D : CubeTermsData hG R₀ P₀ c₀) : ℝ := D.C₁₇ * (D.S.L : ℝ) ^ D.S.mM * D.α₀'

/-- **The data of a cube for a larger threshold** `c₀'`. -/
def relax (D : CubeTermsData hG R₀ P₀ c₀) {c₀' : ℝ} (h : c₀ ≤ c₀') : CubeTermsData hG R₀ P₀ c₀' :=
  { D with hsm := D.hsm.trans h }

end CubeTermsData

/-- **`eq:cube-box-term` for the data of a cube** (`cube_terms_i`): the box term of a term `(j, X, z)` whose domain is at
the `ℓ^∞`-distance at least `d` from the sites where `ζ ≠ 0`. -/
theorem cube_terms_box_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ D.m) {m' : ℕ} (_ : j ≤ m') (_ : m' ≤ D.m)
      {Z : Set (Tor (ellT D.S.L D.S.mT))},
      IsCubeUnion D.S (gridSide D.S (D.S.L ^ D.S.mM) m') Z → Z ⊆ cube4 D.S D.m D.k →
    ∀ (cZ : ZoneChart D.S D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm))) {X : Set (Tor (ellT D.S.L D.S.mT))},
      IsLocDomain D.S j X → (∀ z ∈ X, ∀ w ∉ Z, gridSide D.S (D.S.L ^ D.S.mM) m' / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := D.S) D.Q j α₀ α₁ E₀ κ), ∀ z ∈ D.S.TL j ∩ X,
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ d : ℝ, (∀ x, D.ζ x ≠ 0 → ∀ y ∈ X, d ≤ dist (D.S.ef x) y) →
      ‖boxInt D.Q Z (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm cZ T.E X z) D.h
          (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
        Cct / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize D.S j X)) * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) *
          D.η * Real.exp (-(P₀.δ / 2) * max 0 (d / sp D.S.L D.S.k j - 3 / 2)) := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hCT⟩ := cube_terms_i G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, fun D j hj1 hjn m' hjm hmn Z hZm hZ4 cZ X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a
    hα₁a T z hz hC1 hC2 d hd => ?_⟩
  exact (hCT D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ D.hζ D.hα₀' D.hα₁' D.hsm
    D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq D.hh1 D.hh2 D.hgauge D.H D.η D.hη D.hHl D.hH hj1 hjn hjm
    hmn hZm hZ4 cZ hXl hfarX hα₀ hα₁ hα₀a hα₁a T z hz hC1 hC2).1 d hd

/-- **`lem:cube-terms`(iii) for the data of a cube** (`cube_terms_iii`), with the numbers `β_d` and `c_ζ` fixed: the
bound of the near term `𝗇_𝖥` of a term `(j, X, z)` with `X ⊂ □^{∼3}`, at a distance at least `d₀` from the sites where
`ζ ≠ 0`, and the bound of `𝖼^Z_𝖥 − 𝗇_𝖥` for a box `Z ⊂ □^{∼3}` of `π_{m'}`. -/
theorem cube_terms_near_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ c₀ a Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧ 0 < CM ∧ 0 < C₂₀ ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ D.m)
      (c' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjn.trans (Nat.le_of_succ_le D.hm)))
      {X : Set (Tor (ellT D.S.L D.S.mT))}, IsLocDomain D.S j X → X ⊆ cube3 D.S D.m D.k →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := D.S) D.Q j α₀ α₁ E₀ κ), ∀ z ∈ D.S.TL j ∩ X,
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
      (∀ d₀ : ℝ, (∀ x, D.ζ x ≠ 0 → ∀ y ∈ X, d₀ ≤ dist (D.S.ef x) y) →
        ‖boxInt D.Q (cube0 D.S D.m D.k) (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm c' T.E X z) D.h
            (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
          Cn / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize D.S j X)) * D.η *
            Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp D.S.L D.S.k j - 3 / 2))) ∧
      (∀ {m' : ℕ} (_ : j ≤ m') (_ : m' ≤ D.m) {Z : Set (Tor (ellT D.S.L D.S.mT))},
        IsCubeUnion D.S (gridSide D.S (D.S.L ^ D.S.mM) m') Z → Z ⊆ cube3 D.S D.m D.k →
        ∀ (cZ : ZoneChart D.S D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm))),
          (∀ z ∈ X, ∀ w ∉ Z, gridSide D.S (D.S.L ^ D.S.mM) m' / 2 ≤ dist z w) →
        ‖boxInt D.Q Z (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm cZ T.E X z) D.h
            (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H) -
          boxInt D.Q (cube0 D.S D.m D.k) (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm c' T.E X z) D.h
            (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
          Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize D.S j X)) *
            Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) m' / (8 * sp D.S.L D.S.k j))) * D.η) := by
  obtain ⟨c₀, a, Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hCct, hCn, hCd, hCM, hC₂₀, hIII⟩ :=
    cube_terms_iii G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  refine ⟨c₀, a, Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hCct, hCn, hCd, hCM, hC₂₀, fun D hβ hcD j hj1 hjn c' X hXl hX3
    α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz hCM' hδM hC1 hC2 => ?_⟩
  have hζ : CubeZetaHyp D.S D.m D.k cζ D.ζ := hcD ▸ D.hζ
  obtain ⟨-, h1, h2⟩ := hIII D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd hβ D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ hζ
    D.hα₀' D.hα₁' D.hsm D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq D.hh1 D.hh2 D.hland D.hgauge D.H D.η
    D.hη D.hHl D.hH hj1 hjn c' hXl hX3 hα₀ hα₁ hα₀a hα₁a T z hz hCM' hδM hC1 hC2
  exact ⟨h1, fun hjm hmn Z hZm hZ3 cZ hfar => h2 hjm hmn hZm hZ3 cZ hfar⟩

/-- **`lem:cube-terms`(iv) for the data of a cube** (`cube_terms_iv`), with `β_d` and `c_ζ` fixed: the near function
`N_{□,j}` of the cube for the scale `j` is the sum of the near terms `𝗇` of its terms, those of the action with the
weight `−Nβ_j`, and it is bounded by `C_ns(1 + C₂₀/𝗆)⁶M^{p_ns}E₀η(a_j/a_m)^{β_d}`. -/
theorem cube_terms_near_function (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p) (hδp : 0 < δp)
    (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ (c₀ Cns : ℝ) (pns : ℕ) (a₆ C₂₀ CM : ℝ), 0 < c₀ ∧ 0 < Cns ∧ 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < CM ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ D.m)
      (c₀' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjn.trans (Nat.le_of_succ_le D.hm)))
      (c_u : ZoneChart D.S D.Q univ j (hjn.trans (Nat.le_of_succ_le D.hm))),
      Cns ≤ (D.S.L : ℝ) ^ D.S.mM → 1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
    ∀ (_ : 32 * (ngR D.S D.m j * sp D.S.L D.S.k j) ≤ ellT D.S.L D.S.mT),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
    ∀ (T : OldFamily (S := D.S) D.Q j α₀ α₁ E₀ κ) (βj ℓr : ℝ),
      Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs D.S D.Q (hjn.trans (Nat.le_of_succ_le D.hm)) c_u T βj ℓr →
      32 * (ngR D.S D.m j * sp D.S.L D.S.k j) ≤ ℓr →
      Cns * (D.η + D.γ₀) ≤ 1 →
      Cns * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
      (∫ t in (0 : ℝ)..1, fderiv ℂ (nearFunction c₀' T.E ((N : ℝ) * βj))
          (projL hG (boxB D.Q (cube0 D.S D.m D.k) j (hjn.trans (Nat.le_of_succ_le D.hm)) D.h
            ((t : ℂ) • cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H)))
          (projL hG (fderiv ℂ (boxB D.Q (cube0 D.S D.m D.k) j (hjn.trans (Nat.le_of_succ_le D.hm)) D.h)
            ((t : ℂ) • cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H)
            (cubeFieldA D.S D.Θ D.ζ D.H)))) =
        ∑ p : {p // p ∈ nfPairs D.S (hjn.trans (Nat.le_of_succ_le D.hm)) D.m D.k},
          boxInt D.Q (cube0 D.S D.m D.k) (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm c₀' T.E p.1.1 p.1.2) D.h
            (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H) +
        ∑ z : {z // z ∈ zBox D.S D.m D.k j}, -(((N : ℝ) * βj : ℝ) : ℂ) *
          boxInt D.Q (cube0 D.S D.m D.k) (hjn.trans (Nat.le_of_succ_le D.hm))
            (fun B => actionW (hBase D.S.L j z.1) (zoneE c₀' (dataL hG _ B))) D.h
            (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H) ∧
      ‖∫ t in (0 : ℝ)..1, fderiv ℂ (nearFunction c₀' T.E ((N : ℝ) * βj))
          (projL hG (boxB D.Q (cube0 D.S D.m D.k) j (hjn.trans (Nat.le_of_succ_le D.hm)) D.h
            ((t : ℂ) • cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H)))
          (projL hG (fderiv ℂ (boxB D.Q (cube0 D.S D.m D.k) j (hjn.trans (Nat.le_of_succ_le D.hm)) D.h)
            ((t : ℂ) • cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H)
            (cubeFieldA D.S D.Θ D.ζ D.H)))‖ ≤
        Cns * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((D.S.L : ℝ) ^ D.S.mM) ^ pns * E₀ * D.η *
          (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) ^ β := by
  obtain ⟨c₀, Cns, pns, a₆, C₂₀, CM, hc₀, hCns, ha₆, hC₂₀, hCM, hIV⟩ :=
    cube_terms_iv G hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol β hβ0 hβ1 cζ hcζ
  refine ⟨c₀, Cns, pns, a₆, C₂₀, CM, hc₀, hCns, ha₆, hC₂₀, hCM, fun D hβ hcD j hj1 hjn c₀' c_u hCnsM hδM hℓ
    α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hE₀ hκ hCM' T βj ℓr hRef hℓr hC1 hC2 => ?_⟩
  have hζ : CubeZetaHyp D.S D.m D.k cζ D.ζ := hcD ▸ D.hζ
  have hh3 := D.hh3
  rw [hβ] at hh3
  exact hIV D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd hβ D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ hζ
    D.hα₀' D.hα₁' D.hsm D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq D.hh1 D.hh2 hh3 D.hland D.hgauge
    D.H D.η D.hη D.hHl D.hH hj1 hjn c₀' c_u hCnsM hδM hℓ hα₀ hα₁ hα₀a hα₁a hE₀ hκ hCM' T βj ℓr hRef hℓr hC1 hC2

/-- **`eq:cube-box-term` for an action term** (`cube_terms_i_action`), at the data of a cube. -/
theorem cube_terms_box_bound_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a c₁₅ Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < c₁₅ ∧ 0 < Cct ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ D.m) {m' : ℕ} (_ : j ≤ m') (_ : m' ≤ D.m)
      {Z : Set (Tor (ellT D.S.L D.S.mT))},
      IsCubeUnion D.S (gridSide D.S (D.S.L ^ D.S.mM) m') Z → Z ⊆ cube4 D.S D.m D.k →
    ∀ (cZ : ZoneChart D.S D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm))) (z : Site (SequenceAverages.N0 D.S)),
      (∀ p ∈ actSet D.S j z, ∀ w ∉ Z, gridSide D.S (D.S.L ^ D.S.mM) m' / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ d : ℝ, (∀ x, D.ζ x ≠ 0 → ∀ y ∈ actSet D.S j z, d ≤ dist (D.S.ef x) y) →
      ‖boxInt D.Q Z (hjn.trans (Nat.le_of_succ_le D.hm))
          (fun B => actionW (hBase D.S.L j z) (zoneE cZ (dataL hG _ B))) D.h
          (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
        Cct / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * D.η *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp D.S.L D.S.k j - 3 / 2)) := by
  obtain ⟨c₀, a, c₁₅, Cct, hc₀, ha, hc₁₅, hCct, hCT⟩ := cube_terms_i_action G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, c₁₅, Cct, hc₀, ha, hc₁₅, hCct, fun D j hj1 hjn m' hjm hmn Z hZm hZ4 cZ z hfar α₀ α₁ hα₀ hα₁
    hα₀a hα₁a hC1 hC2 d hd => ?_⟩
  exact (hCT D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ D.hζ D.hα₀' D.hα₁' D.hsm
    D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq D.hh1 D.hh2 D.hgauge D.H D.η D.hη D.hHl D.hH hj1 hjn hjm
    hmn hZm hZ4 cZ z hfar hα₀ hα₁ hα₀a hα₁a hC1 hC2).1 d hd

/-- **`lem:cube-terms`(iii) for an action term** (`cube_terms_iii_action`), at the data of a cube, with `β_d` and `c_ζ`
fixed. -/
theorem cube_terms_near_bounds_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ c₀ a c₁₅ c₁₅' Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < c₁₅ ∧ 0 < c₁₅' ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧
      0 < CM ∧ 0 < C₂₀ ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ D.m)
      (c' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjn.trans (Nat.le_of_succ_le D.hm)))
      (z : Site (SequenceAverages.N0 D.S)), actSet D.S j z ⊆ cube3 D.S D.m D.k →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
      (∀ d₀ : ℝ, (∀ x, D.ζ x ≠ 0 → ∀ y ∈ actSet D.S j z, d₀ ≤ dist (D.S.ef x) y) →
        ‖boxInt D.Q (cube0 D.S D.m D.k) (hjn.trans (Nat.le_of_succ_le D.hm))
            (fun B => actionW (hBase D.S.L j z) (zoneE c' (dataL hG _ B))) D.h
            (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
          Cn / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * D.η *
            Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp D.S.L D.S.k j - 3 / 2))) ∧
      (∀ {m' : ℕ} (_ : j ≤ m') (_ : m' ≤ D.m) {Z : Set (Tor (ellT D.S.L D.S.mT))},
        IsCubeUnion D.S (gridSide D.S (D.S.L ^ D.S.mM) m') Z → Z ⊆ cube3 D.S D.m D.k →
        ∀ (cZ : ZoneChart D.S D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm))),
          (∀ p ∈ actSet D.S j z, ∀ w ∉ Z, gridSide D.S (D.S.L ^ D.S.mM) m' / 2 ≤ dist p w) →
        ‖boxInt D.Q Z (hjn.trans (Nat.le_of_succ_le D.hm))
            (fun B => actionW (hBase D.S.L j z) (zoneE cZ (dataL hG _ B))) D.h
            (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H) -
          boxInt D.Q (cube0 D.S D.m D.k) (hjn.trans (Nat.le_of_succ_le D.hm))
            (fun B => actionW (hBase D.S.L j z) (zoneE c' (dataL hG _ B))) D.h
            (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
          Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅' * min α₀ α₁) ^ 2) *
            Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) m' / (8 * sp D.S.L D.S.k j))) * D.η) := by
  obtain ⟨c₀, a, c₁₅, c₁₅', Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hc₁₅, hc₁₅', hCct, hCn, hCd, hCM, hC₂₀, hIII⟩ :=
    cube_terms_iii_action G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  refine ⟨c₀, a, c₁₅, c₁₅', Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hc₁₅, hc₁₅', hCct, hCn, hCd, hCM, hC₂₀,
    fun D hβ hcD j hj1 hjn c' z hz3 α₀ α₁ hα₀ hα₁ hα₀a hα₁a hCM' hδM hC1 hC2 => ?_⟩
  have hζ : CubeZetaHyp D.S D.m D.k cζ D.ζ := hcD ▸ D.hζ
  obtain ⟨-, h1, h2⟩ := hIII D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd hβ D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ hζ
    D.hα₀' D.hα₁' D.hsm D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq D.hh1 D.hh2 D.hland D.hgauge D.H D.η
    D.hη D.hHl D.hH hj1 hjn c' z hz3 hα₀ hα₁ hα₀a hα₁a hCM' hδM hC1 hC2
  exact ⟨h1, fun hjm hmn Z hZm hZ3 cZ hfar => h2 hjm hmn hZm hZ3 cZ hfar⟩

end RetainedSmallField
end CoreLean
