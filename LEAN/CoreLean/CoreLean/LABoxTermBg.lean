module

public import CoreLean.CubeAsm7
public import CoreLean.LASmallFamily
public import CoreLean.LACubeBoxBg

@[expose] public section

/-! # The division of a term treated by its box, at the background

BALABAN_CORE.tex, proof of `prop:localised-action`(i): "If `τ` is treated by its box, let `□' ∈ 𝒢_λ` be a cube with
`Z_τ ⊂ □'^{∼4}` (Lemma `lem:term-geometry`(iv)). The step on the constituents of the third kind applies to this cube
with `η₀` in the place of `η_{□'}` […]. By Lemma `lem:cube-terms`(ii) for this cube, with the parameter of that
statement equal to `0`, the gauge field `e^{ia₀t𝓗_n}U_{n+1}` is small on `Z_τ` in a gauge for every `t ∈ [0, 1]`, so
that Lemma `lem:box-division` applies. In `eq:box-division` the term of an index `□` vanishes unless `□` is a cube of
some `𝒢_l` whose function does not vanish at some site of `Z_τ`, and then it is `w_τ𝖼^{Z_τ}_τ` in the gauge of `□`, by
`eq:cube-box-real` and Lemma `lem:term-geometry`(iv)."

* `OldTerm.value`: `𝐄_τ(U)` of `def:old-terms`(i).
* `cubeTermSummand`: the summand of `τ` in `𝖪_□` (`eq:cube-constituent`), so that `KCube` is the sum over `τ`
  (`KCube_eq_finsum`).
* `box_sub_Omega`: the box of a term treated by its box lies in `Ω_{j+1}`, `j` its scale (it lies in `□'^{∼4}` for a
  good cube `□'` at scale `λ − 1`, and `□'^{∼8} ⊂ Ω_λ`).
* `zeta_none_box`, `zeta_zero_box`: the functions `ζ_∅` and `ζ_□`, `□` at scale `0`, vanish on the box (the factor
  `b_λ` of `ζ_∅`; `λ ∈ {0, 1}` would follow from `lem:term-geometry`(iv), but `λ ⩾ 2`).
* `box_term_identity_triple`: `𝐄_τ(U_n) − 𝐄_τ(U_{n+1}) = Σ_□ (summand of τ in 𝖪_□)` for a term `(j, X, z)` treated by its
  box: `box_division_term` with `S' = S` and the family `SmallFamily` verified in the gauge of `□'` (`smallFamily_cube`),
  the vanishing of the indices `∅`, the cubes at scale `0`, and the cubes whose function vanishes on the box, and
  `cube_box_identity_bg` for the others. -/

open Set
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

open RetainedUnit (oldSeq critical_oldSeq)

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} {S : SeqDom}

/-- **`𝐄_τ(U)`** (`def:old-terms`(i)): `𝐄^{(j)}(X, (U, J(U))|_X, z)` for a term `(j, X, z)`, `−β_jA(φ_jh^{(j)}_z, U)` for an
action term `(j, z)`. -/
def OldTerm.value (hG : G.LieInput) {n : ℕ} (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) :
    OldTerm S → Config N (SequenceAverages.N0 S) → ℂ
  | .triple j X z, U => E j X (restrictPair S X U (current (aC S) hG U)) z
  | .pair j z, U => -(β j : ℂ) * actionW (fun x => OD.φ j x * hBase S.L j z x) U

/-- **An old term reads the configuration on the bonds of the support only**: its set lies in a layer `Ω_j`, `j ≥ 1`, whose
plaquettes lie in the support. -/
theorem OldTerm.value_congr (hG : G.LieInput) {n : ℕ} (hn : n ≤ S.k) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W)
    {U V : Config N (SequenceAverages.N0 S)} (hUV : ∀ μ x, x ∈ bondsOf W μ → V μ x = U μ x) {τ : OldTerm S}
    (hτ : τ.Mem OD) : OldTerm.value hG OD E β τ V = OldTerm.value hG OD E β τ U := by
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · obtain ⟨hj1, hjn, -, -, -, hXΛ⟩ := hτ
    have hXΩ : X ⊆ S.Ω j := fun w hw => (OD.Λ_sub j hj1 hjn).2 (hXΛ hw)
    have h1 : restrictSupport S (fineSet S X) V = restrictSupport S (fineSet S X) U :=
      restrictSupport_congr fun μ x hx => hUV μ x ⟨hW.mem hj1 (hXΩ hx.1), hW.mem hj1 (hXΩ hx.2)⟩
    have h2 : restrictForm S X (current (aC S) hG V) = restrictForm S X (current (aC S) hG U) :=
      funext fun b => RetainedUnit.current_eq_of_interior S hG (fun ν y hy hy' => hUV ν y ⟨hy, hy'⟩)
        (hW.interior hj1 (hXΩ b.2.1) (hXΩ b.2.2))
    show E j X (restrictPair S X V (current (aC S) hG V)) z = E j X (restrictPair S X U (current (aC S) hG U)) z
    unfold restrictPair
    rw [h1, h2]
  · obtain ⟨hj1, hjn, -, -⟩ := hτ
    show -(β j : ℂ) * actionW (fun x => OD.φ j x * hBase S.L j z x) V =
      -(β j : ℂ) * actionW (fun x => OD.φ j x * hBase S.L j z x) U
    rw [actionW_eq_of_plaq _ U V fun x hx μ ν => ?_]
    have hΛ : S.ef x ∈ OD.Λ j := by
      by_contra h
      exact hx (by rw [OD.φ_out j x h, zero_mul])
    exact plaq_congr_in hUV (hW.plaqIn hj1 ((OD.Λ_sub j hj1 hjn).2 hΛ) μ ν)

open Classical in
/-- **The summand of a term in `𝖪_□`** (`eq:cube-constituent`). -/
def cubeTermSummand {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) (τ : OldTerm S) : ℂ :=
  if hτ : τ.Mem OD ∧ TreatedByBox S OD τ ∧ τ.scale ≤ S.k ∧
      ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ box S n τ ∧ zetaSite (some ⟨m, k⟩) x ≠ 0 then
    termWeight β τ * boxInt Q (box S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) h
      (cubeAp S m k.1 Θ H) (cubeFieldA S Θ (zetaSite (some ⟨m, k⟩)) H)
  else 0

/-- `𝖪_□ = Σ_τ` (summand of `τ`). -/
theorem KCube_eq_finsum {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) :
    KCube Q OD E β m k cZ h Θ H = ∑ᶠ τ : OldTerm S, cubeTermSummand Q OD E β m k cZ h Θ H τ := rfl

omit [NeZero N] in
/-- **The box of a term treated by its box lies in `Ω_{j+1}`** (see the module documentation). -/
theorem box_sub_Omega {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hL : 15 ≤ S.L)
    (OD : OldTermData S n) {τ : OldTerm S} (hτ : τ.Mem OD) (hbox : TreatedByBox S OD τ) :
    box S n τ ⊆ S.Ω (τ.scale + 1) := by
  obtain ⟨⟨k', hk'g, hk'Z⟩, -⟩ := term_geometry_iv hn hR hΩ hL OD hτ hbox
  have hlv2 : τ.scale + 1 ≤ level S n τ.set := by have := hbox.1; omega
  have hlvk : level S n τ.set - 1 ≤ S.k := by have := (level_spec (S := S) n τ.set).1; omega
  intro y hy
  have h8 : y ∈ cube8 S (level S n τ.set - 1) k' :=
    tildeIter_mono S _ _ (by norm_num : 4 ≤ 8) (hk'Z hy)
  have hΩl := hk'g h8
  rw [show level S n τ.set - 1 + 1 = level S n τ.set by omega] at hΩl
  exact S.Ω_anti hlv2 hΩl

omit [NeZero N] in
/-- **`ζ_∅` vanishes on the box of a term treated by its box.** -/
theorem zeta_none_box {n : ℕ} (OD : OldTermData S n) {τ : OldTerm S} (hbox : TreatedByBox S OD τ)
    (y : Site (SequenceAverages.N0 S)) (hy : S.ef y ∈ box S n τ) : zetaSite (S := S) (n := n) none y = 0 := by
  obtain ⟨hlvn, hspec⟩ := level_spec (S := S) n τ.set
  have hlv1 : 1 ≤ level S n τ.set := by have := hbox.1; omega
  show ∏ m ∈ Finset.range (n + 1), badFn S m (S.ef y) = 0
  exact Finset.prod_eq_zero (Finset.mem_range.2 (by omega)) (hspec hlv1 _ hy)

omit [NeZero N] in
/-- **A regular field of the new sequence is regular for the old one**: the conditions of the old sequence are those of
the new one at the scales `j ⩽ n`, and none at the larger scales (`Ω_j = ∅`). -/
theorem regular_oldSeq {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {α : ℝ} (hU : RegularField S hG U α) : RegularField (oldSeq S n) hG U α := by
  refine ⟨hU.1, fun j hj => ⟨fun μ ν x hμν hP => ?_, fun μ x hx hx' => ?_⟩⟩
  · by_cases hjn : j ≤ n
    · have e : (oldSeq S n).Ω j = S.Ω j := if_pos hjn
      rw [e] at hP
      exact (hU.2 j hj).1 μ ν x hμν hP
    · exfalso
      have e : (oldSeq S n).Ω j = ∅ := if_neg hjn
      have := hP.1
      simp only [e, Set.preimage_empty] at this
      exact this
  · by_cases hjn : j ≤ n
    · have e : (oldSeq S n).Ω j = S.Ω j := if_pos hjn
      rw [e] at hx hx'
      exact (hU.2 j hj).2 μ x hx hx'
    · exfalso
      have e : (oldSeq S n).Ω j = ∅ := if_neg hjn
      simp only [e] at hx
      exact hx

omit [NeZero N] in
/-- A field which is regular on a support for the new sequence is regular there for the old one. -/
theorem regularOn_oldSeq {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ}
    {W : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (hU : RegularOn S hG W U α) : RegularOn (oldSeq S n) hG W U α :=
  ⟨hU.1, WalkFamilies.baseFieldBounds_oldSeq hG S n hU.2⟩

/-- A collar of `Ω₁` is one for the old sequence. -/
theorem supportCollar_oldSeq {S : SeqDom} {n : ℕ} {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W) :
    SupportCollar (oldSeq S n) W := fun x y hy h => by
  have hy' : y ∈ (if 1 ≤ n then S.Ω 1 else ∅) := hy
  split_ifs at hy' with h1
  · exact hW x y hy' h
  · exact absurd hy' (Set.notMem_empty _)

omit [NeZero N] in
/-- **The functions of the cubes at scale `0` vanish on the box of a term treated by its box.** -/
theorem zeta_zero_box {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hL : 15 ≤ S.L)
    (OD : OldTermData S n) {τ : OldTerm S} (hτ : τ.Mem OD) (hbox : TreatedByBox S OD τ) (m : Fin (n + 1))
    (hm : (m : ℕ) = 0) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) (y : Site (SequenceAverages.N0 S))
    (hy : S.ef y ∈ box S n τ) : zetaSite (S := S) (n := n) (some ⟨m, k⟩) y = 0 := by
  by_contra hne
  obtain ⟨-, hcubes⟩ := term_geometry_iv hn hR hΩ hL OD hτ hbox
  have h1 := (hcubes m k ⟨S.ef y, hy, hne⟩).1
  have hlv2 : 2 ≤ level S n τ.set := by have := hbox.1; have := OldTerm.scale_mem hτ; omega
  omega

open Classical in
/-- **The division of a term `(j, X, z)` treated by its box, at the background** (see the module documentation). -/
theorem box_term_identity_triple (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cg ρ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cg ∧ 0 < ρ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
      (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM), 10 * S.L ^ S.mM < S.L ^ S.mT →
      Q.βd ≤ Q.P.βb → 6 ≤ S.L ^ S.mM → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k), 27 ≤ S.R → S.Ω (n + 2) = ∅ → 15 ≤ S.L →
      4 * (S.L ^ n + 2) < SequenceAverages.N0 S →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportCollar S W →
    ∀ (OD : OldTermData S n) (U₀ U₁ : Config N (SequenceAverages.N0 S)),
      RegularOn S hG W U₀ Q.P.aV0 → CriticalField S hG U₀ →
      RegularOn (oldSeq S n) hG W U₁ Q.P.aV0 → CriticalField (oldSeq S n) hG U₁ →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, u x ∈ G.carrier) → (∀ μ x, H μ x ∈ G.lie) → U₁ = (expMul (aC S) H U₀).gauge u →
    ∀ (αb C₁₇ η : ℝ), 0 < αb → 0 ≤ C₁₇ → 0 < η →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1 →
    ∀ (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        CubeChart Q m (Nat.lt_of_lt_of_le m.2 hn) k.1)
      (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        CubeGauge Q m (Nat.lt_of_lt_of_le m.2 hn) k.1 αb αb (baseSite S m k.1)),
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), 1 ≤ (m : ℕ) →
        BgCube Q U₀ αb C₁₇ m (Nat.lt_of_lt_of_le m.2 hn) k.1 (cc m k) (gg m k)) →
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), 1 ≤ (m : ℕ) →
        FieldBounds S (cube4 S m k.1) m U₀ Q.βd η H) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ) (E : ℕ → TermFamily (N := N) S), (∀ j, E j = (T j).E) →
    ∀ (β : ℕ → ℝ) (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj),
      Cg * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) < ρ * min α₀ α₁ →
    ∀ (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (z : Tor (ellT S.L S.mT)),
      (OldTerm.triple j X z).Mem OD → TreatedByBox S OD (.triple j X z) →
      OldTerm.value hG OD E β (.triple j X z) U₁ - OldTerm.value hG OD E β (.triple j X z) U₀ =
        ∑ m : Fin (n + 1), ∑ k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k},
          cubeTermSummand Q OD E β m k cZ
            ((gg m k).h (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
              (restrictForm S (cube0 S m k.1) (current (aC S) hG U₀)))
              (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) 0)
            (cubeTheta (gg m k) (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
              (restrictForm S (cube0 S m k.1) (current (aC S) hG U₀)))
              (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) 0)
            H (.triple j X z) := by
  classical
  obtain ⟨a₁, c'₁, rB₁, ha₁, hc'₁, hrB₁, hBD⟩ := box_division_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀, a₂, Cct, rB₂, c'₂, hc₀, ha₂, hCct, hrB₂, hc'₂, hCB⟩ :=
    cube_box_identity_bg G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨Cr, hCr, hSF⟩ := smallFamily_cube G hG hGc R₀ P₀ hP₀
  set a := min (min a₁ a₂) 1 with hadef
  have ha : 0 < a := lt_min (lt_min ha₁ ha₂) one_pos
  set ρ := min (min c'₁ c'₂) (min (min (rB₁ / a) (rB₂ / a)) (min 1 (1 / a))) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hc'₁ hc'₂) (lt_min (lt_min (by positivity) (by positivity)) (lt_min one_pos
    (by positivity)))
  refine ⟨c₀, a, max Cct Cr, ρ, hc₀, ha, lt_max_of_lt_left hCct, hρ, ?_⟩
  intro S Q hSL hSame hϱ hM h10 hβd hM6 hRMS n hn hR hΩ hL hN4 W hcolW OD U₀ U₁ hreg₀ hcrit₀ hreg₁ hcrit₁ H u hu hHr hU₁
    αb C₁₇ η hαb hC₁₇ hη hsm h16 cc gg hBg hF α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T E hET β cZ hsmall j X z hτ hbox
  -- the numbers
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * αb with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by have := S.Lpos; positivity
  set mα := min α₀ α₁ with hmαdef
  have hmα : 0 < mα := lt_min hα₀ hα₁
  have hmαa : mα ≤ a := (min_le_left _ _).trans hα₀a
  set rZ := ρ * mα with hrZdef
  have hCg := hsmall
  have hηγ : 0 ≤ η + γ₀ := by linarith
  have hCct' : Cct * (η + γ₀) < rZ := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hηγ) hCg
  have hCr' : Cr * (η + γ₀) < rZ := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hηγ) hCg
  have hrZ1 : rZ ≤ 1 := by
    have h1 : ρ ≤ 1 / a := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ρ * mα ≤ 1 / a * a := mul_le_mul h1 hmαa hmα.le (by positivity)
    rw [one_div, inv_mul_cancel₀ ha.ne'] at h2
    exact h2
  have hrZm : rZ ≤ mα := by
    have h1 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc rZ = ρ * mα := rfl
      _ ≤ 1 * mα := mul_le_mul_of_nonneg_right h1 hmα.le
      _ = mα := one_mul _
  have hrB : ∀ r : ℝ, 0 < r → ρ ≤ r / a → rZ ≤ r := fun r _ h => by
    have h2 : ρ * mα ≤ r / a * a := mul_le_mul h hmαa hmα.le (by positivity)
    rw [div_mul_cancel₀ _ ha.ne'] at h2
    exact h2
  have hrB₁ : rZ ≤ rB₁ := hrB rB₁ hrB₁ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hrB₂ : rZ ≤ rB₂ := hrB rB₂ hrB₂ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hrc₁ : rZ ≤ c'₁ * mα :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hmα.le
  have hrc₂ : rZ ≤ c'₂ * mα :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hmα.le
  -- the term
  have hτ' := hτ
  obtain ⟨hj1, hjn, hzZ, hXl, hzX, -⟩ := hτ
  have hlvn := (level_spec (S := S) n X).1
  have hlv : j + 1 + OD.Nt ≤ level S n X := hbox.1
  set lv := level S n X with hlvdef
  have hnk : n ≤ S.k := by omega
  have hlvk : lv - 1 ≤ S.k := by omega
  have hjlv : j ≤ lv - 1 := by omega
  have hjk : j ≤ S.k := by omega
  have hZc : IsCubeUnion S (gridSide S (S.L ^ S.mM) (lv - 1)) (Zl S lv X) := Zl_isCubeUnion S lv X
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) (Zl S lv X) :=
    isCubeUnion_lower S hlvk (by omega) hZc
  have hfar := Zl_far' S hjlv hlvk hXl
  have hzT : z ∈ S.TL j ∩ X := ⟨(OD.Zs_sub j hzZ).1, hzX⟩
  obtain ⟨⟨k', hk'g, hk'Z⟩, hcubes⟩ := term_geometry_iv hn hR hΩ hL OD hτ' hbox
  -- the partition of the sequence
  set ζ : GIdx S n → Site (SequenceAverages.N0 S) → ℝ := fun i => zetaSite i with hζdef
  have hζ0 : ∀ i y, 0 ≤ ζ i y := fun i y => ((scale_partition_i (S := S) hnk (S.ef y)).2.1 i).1
  have hζ1 : ∀ y, ∑ i, ζ i y = 1 := fun y => (scale_partition_i (S := S) hnk (S.ef y)).2.2
  -- the family is small in the gauge of the cube `□'` at scale `λ − 1`
  set m' : Fin (n + 1) := ⟨lv - 1, by omega⟩ with hm'def
  have hm'1 : 1 ≤ (m' : ℕ) := by show 1 ≤ lv - 1; omega
  have hB' := hBg m' ⟨k', hk'g⟩ hm'1
  have hsub04' := cube4_sub_cube0 S hlvk k'
  have hU' : ∀ μ x, x ∈ bondsOf (fineSet S (cube4 S (lv - 1) k')) μ →
      U₀.gauge (cubeTheta (gg m' ⟨k', hk'g⟩) (cubeMkPair (lv - 1) k' 0
        (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀)
        (restrictForm S (cube0 S (lv - 1) k') (current (aC S) hG U₀)))
        (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀) 0) μ x =
      expU ((Complex.I * aC S) • (gg m' ⟨k', hk'g⟩).h (cubeMkPair (lv - 1) k' 0
        (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀)
        (restrictForm S (cube0 S (lv - 1) k') (current (aC S) hG U₀)))
        (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀) 0 μ x) := fun μ x hx => by
    have hx0 : (μ, x) ∈ supportBondSet S (fineSet S (cube0 S (lv - 1) k')) := ⟨hsub04' hx.1, hsub04' hx.2⟩
    have e : pairConfig S (cubeMkPair (lv - 1) k' 0 (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀)
        (restrictForm S (cube0 S (lv - 1) k') (current (aC S) hG U₀))) μ x = U₀ μ x := by
      have e0 := cubeMkPair_zero S (lv - 1) k' (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀)
        (restrictForm S (cube0 S (lv - 1) k') (current (aC S) hG U₀))
      rw [e0]; exact configValue_on S _ hx0
    have h := hB'.gauge μ x hx0
    unfold Config.gauge at h ⊢
    rw [e] at h
    exact h
  have hr1 : sp S.L S.k j / sp S.L S.k (lv - 1) ≤ 1 :=
    (div_le_one (Lattices.sp_pos (k := S.k) S.Lpos _)).2 (Lattices.SeqDom.sp_mono S hjlv)
  have hr0 : 0 ≤ sp S.L S.k j / sp S.L S.k (lv - 1) :=
    div_nonneg (Lattices.sp_pos (k := S.k) S.Lpos _).le (Lattices.sp_pos (k := S.k) S.Lpos _).le
  have hCr1 : Cr * (η + γ₀) ≤ 1 := hCr'.le.trans hrZ1
  have hCrh : Cr * (sp S.L S.k j / sp S.L S.k (lv - 1)) * (η + γ₀) < rZ := by
    have : Cr * (sp S.L S.k j / sp S.L S.k (lv - 1)) * (η + γ₀) ≤ Cr * (η + γ₀) := by
      have h1 : Cr * (sp S.L S.k j / sp S.L S.k (lv - 1)) ≤ Cr := mul_le_of_le_one_right hCr.le hr1
      exact mul_le_mul_of_nonneg_right h1 hηγ
    linarith
  have hsf := hSF S Q hSL hSame hϱ hM (n := lv - 1) (by omega) k' hj1 hjlv hjlv le_rfl hZc hk'Z
    _ hB'.theta (fun x _ Z => (SmallPlaquettes.norm_Ad_unitary G (hB'.theta x) Z).le.trans
      (by linarith [norm_nonneg Z])) _ H hB'.lie hHr U₀ hU' hη hγ₀ hB'.h1 (hF m' ⟨k', hk'g⟩ hm'1).sup hCr1 rZ hCrh
    ζ hζ0 hζ1
  -- `lem:box-division`
  have hZΩ : ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ Zl S lv X → S.ef x ∈ S.Ω j := fun x hx =>
    S.Ω_anti (Nat.le_succ j) (box_sub_Omega hn hR hΩ hL OD hτ' hbox hx)
  obtain ⟨hdiv, hvan⟩ := hBD S Q hSL hSame hϱ hM hβd (n := lv - 1) hlvk hj1 hjlv hZj (cZ (.triple j X z) hjk) hXl
    hfar hα₀ hα₁ (hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))) (T j) z hzT (oldSeq S n) rfl rfl rfl hRMS
    (fun x hx => by
      show S.ef x ∈ (if j ≤ n then S.Ω j else ∅)
      rw [if_pos (show j ≤ n from (OldTerm.scale_mem hτ').2)]; exact hZΩ x hx) (supportCollar_oldSeq hcolW) U₀ U₁
    (regularOn_oldSeq hreg₀)
    (critical_oldSeq hG S (by omega) hΩ hRMS hcrit₀) hreg₁ hcrit₁ H u hu hU₁ ζ hζ1 rZ hrB₁ hrc₁ hsf
  show E j X (restrictPair S X U₁ (current (aC S) hG U₁)) z - E j X (restrictPair S X U₀ (current (aC S) hG U₀)) z = _
  rw [hET j]
  refine hdiv.trans ?_
  rw [Fintype.sum_option, Fintype.sum_sigma]
  have hnone : ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF Q (Zl S lv X) j (hjlv.trans hlvk) rZ
      (nearTerm (cZ (.triple j X z) hjk) (T j).E X z)
      (expMul (aC S) (fun μ y => ((t + r * ζ none y : ℝ) : ℂ) • H μ y) U₀)) 0 = 0 := by
    have h0 := hvan none (fun y hy => zeta_none_box OD hbox y hy)
    simp only [h0, intervalIntegral.integral_zero]
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  unfold cubeTermSummand
  by_cases hc : ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ box S n (.triple j X z) ∧
      zetaSite (S := S) (n := n) (some ⟨m, k⟩) x ≠ 0
  · rw [dif_pos ⟨hτ', hbox, hjk, hc⟩]
    obtain ⟨hlvm0, hZ4, -, -⟩ := hcubes m k (by obtain ⟨x, hx, hne⟩ := hc; exact ⟨S.ef x, hx, hne⟩)
    have hlvm : lv = (m : ℕ) ∨ lv = (m : ℕ) + 1 := hlvm0
    have hm1 : 1 ≤ (m : ℕ) := by omega
    have hmn := m.2
    have hjm : j ≤ (m : ℕ) := by omega
    have hlvm' : lv - 1 ≤ (m : ℕ) := by omega
    have hN4m : 4 * (S.L ^ (m : ℕ) + 2) < SequenceAverages.N0 S := by
      have : S.L ^ (m : ℕ) ≤ S.L ^ n := Nat.pow_le_pow_right S.Lpos (by omega)
      omega
    have hrm1 : sp S.L S.k j / sp S.L S.k m ≤ 1 :=
      (div_le_one (Lattices.sp_pos (k := S.k) S.Lpos _)).2 (Lattices.SeqDom.sp_mono S hjm)
    have hCt1 : Cct * (η + γ₀) ≤ 1 := hCct'.le.trans hrZ1
    have hCth : Cct * (sp S.L S.k j / sp S.L S.k m) * (η + γ₀) ≤ Cct * (η + γ₀) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCct.le hrm1) hηγ
    have hid := hCB S Q hSL hSame hϱ hM h10 hβd hM6 U₀ αb C₁₇ hαb hC₁₇ hsm h16 m (Nat.lt_of_lt_of_le m.2 hn) hm1
      k.1 k.2 (cc m k) (gg m k) (hBg m k hm1) H η hη hHr hN4m (hF m k hm1) m.2 hnk hj1 hjm hjlv hlvm' hZc hZ4
      (cZ (.triple j X z) hjk) hXl hfar hα₀ hα₁ (hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))) (T j) z hzT hCt1
      (hCth.trans (hCct'.le.trans hrZm)) rZ (lt_of_le_of_lt hCth hCct') hrB₂ hrc₂
    show _ = 1 * _
    rw [one_mul]
    show _ = boxInt Q (Zl S lv X) hjk (nearTerm (cZ (.triple j X z) hjk) (E j) X z) _ _ _
    rw [hET j, hid]
  · rw [dif_neg (fun h => hc h.2.2.2)]
    have h0 := hvan (some ⟨m, k⟩) (fun y hy => by
      by_contra hne
      exact hc ⟨y, hy, hne⟩)
    simp only [h0, intervalIntegral.integral_zero]

omit [NeZero N] in
/-- **The support of `h^{(j)}_z` lies in the set `actSet` of the action term.** -/
theorem hBase_mem_actSet {j : ℕ} {z x : Site (SequenceAverages.N0 S)} (hx : hBase S.L j z x ≠ 0) :
    S.ef x ∈ actSet S j z := fun μ => by
  have h := hBase_mem_set hx
  have h1 : ‖S.ef x - S.ef z‖ ≤ sp S.L S.k j := by
    have := mem_cell.1 h
    linarith
  have h2 : ‖(S.ef x - S.ef z) μ‖ ≤ ‖S.ef x - S.ef z‖ := norm_le_pi_norm _ μ
  have h3 : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := WalkFamilies.sp_eq_a0 j
  have ha := a0_pos S
  nlinarith

open Classical in
/-- **The division of an action term `(j, z)` treated by its box, at the background** (see the module
documentation). -/
theorem box_term_identity_pair (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cg ρ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cg ∧ 0 < ρ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
      (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM), 10 * S.L ^ S.mM < S.L ^ S.mT →
      Q.βd ≤ Q.P.βb → 6 ≤ S.L ^ S.mM → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k), 27 ≤ S.R → S.Ω (n + 2) = ∅ → 15 ≤ S.L →
      4 * (S.L ^ n + 2) < SequenceAverages.N0 S →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportCollar S W →
    ∀ (OD : OldTermData S n) (U₀ U₁ : Config N (SequenceAverages.N0 S)),
      RegularOn S hG W U₀ Q.P.aV0 → CriticalField S hG U₀ →
      RegularOn (oldSeq S n) hG W U₁ Q.P.aV0 → CriticalField (oldSeq S n) hG U₁ →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, u x ∈ G.carrier) → (∀ μ x, H μ x ∈ G.lie) → U₁ = (expMul (aC S) H U₀).gauge u →
    ∀ (αb C₁₇ η : ℝ), 0 < αb → 0 ≤ C₁₇ → 0 < η →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1 →
    ∀ (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        CubeChart Q m (Nat.lt_of_lt_of_le m.2 hn) k.1)
      (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        CubeGauge Q m (Nat.lt_of_lt_of_le m.2 hn) k.1 αb αb (baseSite S m k.1)),
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), 1 ≤ (m : ℕ) →
        BgCube Q U₀ αb C₁₇ m (Nat.lt_of_lt_of_le m.2 hn) k.1 (cc m k) (gg m k)) →
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), 1 ≤ (m : ℕ) →
        FieldBounds S (cube4 S m k.1) m U₀ Q.βd η H) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj),
      Cg * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) < ρ * min α₀ α₁ →
    ∀ (j : ℕ) (z : Site (SequenceAverages.N0 S)),
      (OldTerm.pair j z).Mem OD → TreatedByBox S OD (.pair j z) →
      OldTerm.value hG OD E β (.pair j z) U₁ - OldTerm.value hG OD E β (.pair j z) U₀ =
        ∑ m : Fin (n + 1), ∑ k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k},
          cubeTermSummand Q OD E β m k cZ
            ((gg m k).h (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
              (restrictForm S (cube0 S m k.1) (current (aC S) hG U₀)))
              (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) 0)
            (cubeTheta (gg m k) (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
              (restrictForm S (cube0 S m k.1) (current (aC S) hG U₀)))
              (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) 0)
            H (.pair j z) := by
  classical
  obtain ⟨a₁, c'₁, rB₁, ha₁, hc'₁, hrB₁, hBD⟩ := box_division_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀, a₂, Cct, rB₂, hc₀, ha₂, hCct, hrB₂, hCB⟩ :=
    cube_box_identity_bg_action G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨Cr, hCr, hSF⟩ := smallFamily_cube G hG hGc R₀ P₀ hP₀
  set a := min (min a₁ a₂) 1 with hadef
  have ha : 0 < a := lt_min (lt_min ha₁ ha₂) one_pos
  set ρ := min c'₁ (min (min (rB₁ / a) (rB₂ / a)) (min 1 (1 / a))) with hρdef
  have hρ : 0 < ρ := lt_min hc'₁ (lt_min (lt_min (by positivity) (by positivity)) (lt_min one_pos
    (by positivity)))
  refine ⟨c₀, a, max Cct Cr, ρ, hc₀, ha, lt_max_of_lt_left hCct, hρ, ?_⟩
  intro S Q hSL hSame hϱ hM h10 hβd hM6 hRMS n hn hR hΩ hL hN4 W hcolW OD U₀ U₁ hreg₀ hcrit₀ hreg₁ hcrit₁ H u hu hHr hU₁
    αb C₁₇ η hαb hC₁₇ hη hsm h16 cc gg hBg hF α₀ α₁ hα₀ hα₁ hα₀a hα₁a E β cZ hsmall j z hτ hbox
  -- the numbers
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * αb with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by have := S.Lpos; positivity
  set mα := min α₀ α₁ with hmαdef
  have hmα : 0 < mα := lt_min hα₀ hα₁
  have hmαa : mα ≤ a := (min_le_left _ _).trans hα₀a
  set rZ := ρ * mα with hrZdef
  have hCg := hsmall
  have hηγ : 0 ≤ η + γ₀ := by linarith
  have hCct' : Cct * (η + γ₀) < rZ := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hηγ) hCg
  have hCr' : Cr * (η + γ₀) < rZ := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hηγ) hCg
  have hrZ1 : rZ ≤ 1 := by
    have h1 : ρ ≤ 1 / a := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ρ * mα ≤ 1 / a * a := mul_le_mul h1 hmαa hmα.le (by positivity)
    rw [one_div, inv_mul_cancel₀ ha.ne'] at h2
    exact h2
  have hrZm : rZ ≤ mα := by
    have h1 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc rZ = ρ * mα := rfl
      _ ≤ 1 * mα := mul_le_mul_of_nonneg_right h1 hmα.le
      _ = mα := one_mul _
  have hrB : ∀ r : ℝ, 0 < r → ρ ≤ r / a → rZ ≤ r := fun r _ h => by
    have h2 : ρ * mα ≤ r / a * a := mul_le_mul h hmαa hmα.le (by positivity)
    rw [div_mul_cancel₀ _ ha.ne'] at h2
    exact h2
  have hrB₁ : rZ ≤ rB₁ := hrB rB₁ hrB₁ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hrB₂ : rZ ≤ rB₂ := hrB rB₂ hrB₂ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hrc₁ : rZ ≤ c'₁ * mα := mul_le_mul_of_nonneg_right (min_le_left _ _) hmα.le
  -- the term
  have hτ' := hτ
  obtain ⟨hj1, hjn, hzL, -⟩ := hτ
  have hlvn := (level_spec (S := S) n (OldTerm.pair (S := S) j z).set).1
  have hlv : j + 1 + OD.Nt ≤ level S n (OldTerm.pair (S := S) j z).set := hbox.1
  set lv := level S n (OldTerm.pair (S := S) j z).set with hlvdef
  have hnk : n ≤ S.k := by omega
  have hlvk : lv - 1 ≤ S.k := by omega
  have hjlv : j ≤ lv - 1 := by omega
  have hjk : j ≤ S.k := by omega
  set Zb := Zl S lv (OldTerm.pair (S := S) j z).set with hZbdef
  have hZc : IsCubeUnion S (gridSide S (S.L ^ S.mM) (lv - 1)) Zb := Zl_isCubeUnion S lv _
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Zb :=
    isCubeUnion_lower S hlvk (by omega) hZc
  have hfar := actSet_box_far S hjlv hlvk hM6 hzL
  obtain ⟨⟨k', hk'g, hk'Z⟩, hcubes⟩ := term_geometry_iv hn hR hΩ hL OD hτ' hbox
  -- `φ_j = 1` on the support of `h^{(j)}_z`
  have hφ : ∀ x, hBase S.L j z x ≠ 0 → OD.φ j x = 1 := fun x hx => by
    have hxZ : S.ef x ∈ Zb := by
      by_contra hxZ
      have h1 := hfar (S.ef x) (hBase_mem_actSet hx) (S.ef x) hxZ
      rw [dist_self] at h1
      have h2 := gridSide_pos S S.mM (lv - 1)
      linarith
    exact OD.φ_one j x (box_sub_Omega hn hR hΩ hL OD hτ' hbox hxZ)
  -- the partition of the sequence
  set ζ : GIdx S n → Site (SequenceAverages.N0 S) → ℝ := fun i => zetaSite i with hζdef
  have hζ0 : ∀ i y, 0 ≤ ζ i y := fun i y => ((scale_partition_i (S := S) hnk (S.ef y)).2.1 i).1
  have hζ1 : ∀ y, ∑ i, ζ i y = 1 := fun y => (scale_partition_i (S := S) hnk (S.ef y)).2.2
  -- the family is small in the gauge of the cube `□'` at scale `λ − 1`
  set m' : Fin (n + 1) := ⟨lv - 1, by omega⟩ with hm'def
  have hm'1 : 1 ≤ (m' : ℕ) := by show 1 ≤ lv - 1; omega
  have hB' := hBg m' ⟨k', hk'g⟩ hm'1
  have hsub04' := cube4_sub_cube0 S hlvk k'
  have hU' : ∀ μ x, x ∈ bondsOf (fineSet S (cube4 S (lv - 1) k')) μ →
      U₀.gauge (cubeTheta (gg m' ⟨k', hk'g⟩) (cubeMkPair (lv - 1) k' 0
        (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀)
        (restrictForm S (cube0 S (lv - 1) k') (current (aC S) hG U₀)))
        (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀) 0) μ x =
      expU ((Complex.I * aC S) • (gg m' ⟨k', hk'g⟩).h (cubeMkPair (lv - 1) k' 0
        (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀)
        (restrictForm S (cube0 S (lv - 1) k') (current (aC S) hG U₀)))
        (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀) 0 μ x) := fun μ x hx => by
    have hx0 : (μ, x) ∈ supportBondSet S (fineSet S (cube0 S (lv - 1) k')) := ⟨hsub04' hx.1, hsub04' hx.2⟩
    have e : pairConfig S (cubeMkPair (lv - 1) k' 0 (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀)
        (restrictForm S (cube0 S (lv - 1) k') (current (aC S) hG U₀))) μ x = U₀ μ x := by
      have e0 := cubeMkPair_zero S (lv - 1) k' (restrictSupport S (fineSet S (cube0 S (lv - 1) k')) U₀)
        (restrictForm S (cube0 S (lv - 1) k') (current (aC S) hG U₀))
      rw [e0]; exact configValue_on S _ hx0
    have h := hB'.gauge μ x hx0
    unfold Config.gauge at h ⊢
    rw [e] at h
    exact h
  have hr1 : sp S.L S.k j / sp S.L S.k (lv - 1) ≤ 1 :=
    (div_le_one (Lattices.sp_pos (k := S.k) S.Lpos _)).2 (Lattices.SeqDom.sp_mono S hjlv)
  have hCr1 : Cr * (η + γ₀) ≤ 1 := hCr'.le.trans hrZ1
  have hCrh : Cr * (sp S.L S.k j / sp S.L S.k (lv - 1)) * (η + γ₀) < rZ := by
    have : Cr * (sp S.L S.k j / sp S.L S.k (lv - 1)) * (η + γ₀) ≤ Cr * (η + γ₀) := by
      have h1 : Cr * (sp S.L S.k j / sp S.L S.k (lv - 1)) ≤ Cr := mul_le_of_le_one_right hCr.le hr1
      exact mul_le_mul_of_nonneg_right h1 hηγ
    linarith
  have hsf := hSF S Q hSL hSame hϱ hM (n := lv - 1) (by omega) k' hj1 hjlv hjlv le_rfl hZc hk'Z
    _ hB'.theta (fun x _ Z => (SmallPlaquettes.norm_Ad_unitary G (hB'.theta x) Z).le.trans
      (by linarith [norm_nonneg Z])) _ H hB'.lie hHr U₀ hU' hη hγ₀ hB'.h1 (hF m' ⟨k', hk'g⟩ hm'1).sup hCr1 rZ hCrh
    ζ hζ0 hζ1
  -- `lem:box-division`
  have hZΩ : ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ Zb → S.ef x ∈ S.Ω j := fun x hx =>
    S.Ω_anti (Nat.le_succ j) (box_sub_Omega hn hR hΩ hL OD hτ' hbox hx)
  obtain ⟨hdiv, hvan⟩ := hBD S Q hSL hSame hϱ hM hβd (n := lv - 1) hlvk hj1 hjlv hZj (cZ (.pair j z) hjk) z
    hfar hα₀ hα₁ (hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))) (β j) (OD.φ j) hφ (oldSeq S n) rfl rfl rfl hRMS
    (fun x hx => by
      show S.ef x ∈ (if j ≤ n then S.Ω j else ∅)
      rw [if_pos (show j ≤ n from (OldTerm.scale_mem hτ').2)]; exact hZΩ x hx) (supportCollar_oldSeq hcolW) U₀ U₁
    (regularOn_oldSeq hreg₀)
    (critical_oldSeq hG S (by omega) hΩ hRMS hcrit₀) hreg₁ hcrit₁ H u hu hU₁ ζ hζ1 rZ hrB₁ hrc₁ hsf
  show -(β j : ℂ) * actionW (fun x => OD.φ j x * hBase S.L j z x) U₁ -
    -(β j : ℂ) * actionW (fun x => OD.φ j x * hBase S.L j z x) U₀ = _
  refine hdiv.trans ?_
  rw [Fintype.sum_option, Fintype.sum_sigma]
  have h0n := hvan none (fun y hy => zeta_none_box OD hbox y hy)
  simp only [h0n, intervalIntegral.integral_zero, zero_add]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  unfold cubeTermSummand
  by_cases hc : ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ box S n (.pair j z) ∧
      zetaSite (S := S) (n := n) (some ⟨m, k⟩) x ≠ 0
  · rw [dif_pos ⟨hτ', hbox, hjk, hc⟩]
    obtain ⟨hlvm0, hZ4, -, -⟩ := hcubes m k (by obtain ⟨x, hx, hne⟩ := hc; exact ⟨S.ef x, hx, hne⟩)
    have hlvm : lv = (m : ℕ) ∨ lv = (m : ℕ) + 1 := hlvm0
    have hm1 : 1 ≤ (m : ℕ) := by omega
    have hmn := m.2
    have hjm : j ≤ (m : ℕ) := by omega
    have hlvm' : lv - 1 ≤ (m : ℕ) := by omega
    have hN4m : 4 * (S.L ^ (m : ℕ) + 2) < SequenceAverages.N0 S := by
      have : S.L ^ (m : ℕ) ≤ S.L ^ n := Nat.pow_le_pow_right S.Lpos (by omega)
      omega
    have hrm1 : sp S.L S.k j / sp S.L S.k m ≤ 1 :=
      (div_le_one (Lattices.sp_pos (k := S.k) S.Lpos _)).2 (Lattices.SeqDom.sp_mono S hjm)
    have hCt1 : Cct * (η + γ₀) ≤ 1 := hCct'.le.trans hrZ1
    have hCth : Cct * (sp S.L S.k j / sp S.L S.k m) * (η + γ₀) ≤ Cct * (η + γ₀) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCct.le hrm1) hηγ
    have hid := hCB S Q hSL hSame hϱ hM h10 hβd hM6 U₀ αb C₁₇ hαb hC₁₇ hsm h16 m (Nat.lt_of_lt_of_le m.2 hn) hm1
      k.1 k.2 (cc m k) (gg m k) (hBg m k hm1) H η hη hHr hN4m (hF m k hm1) m.2 hnk hj1 hjm hjlv hlvm' hZc hZ4
      (cZ (.pair j z) hjk) z hfar hα₀ hα₁ (hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))) hCt1
      (hCth.trans (hCct'.le.trans hrZm)) rZ (lt_of_le_of_lt hCth hCct') hrB₂
    refine Eq.trans ?_ (congrArg (fun w => -(β j : ℂ) * w) hid).symm
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact congrFun (deriv_const_mul_field' (-(β j : ℂ))) 0
  · rw [dif_neg (fun h => hc h.2.2.2)]
    have h0 := hvan (some ⟨m, k⟩) (fun y hy => by
      by_contra hne
      exact hc ⟨y, hy, hne⟩)
    simp only [h0, intervalIntegral.integral_zero]

end RetainedSmallField
end CoreLean
