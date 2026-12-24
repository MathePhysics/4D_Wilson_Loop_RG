module

public import CoreLean.PairTerms8

@[expose] public section

/-! # `lem:pair-terms`: the statement

BALABAN_CORE.tex, `lem:pair-terms` ("The Determinant and the Jacobian as Functions of the Pair"), parts (i) and (ii),
in the setting of `Setting` and `DetData` (the setting of `lem:determinant-polymers` for the step, with its region `Λ`,
its number `κ₁ ≥ 2`, and `B_r ≥ 1`). `PairTermsStatement` collects:

(i) for every bond `c` of `T^{(n+1)}`: `X_c` is a polymer of `π_{n+1}` (a domain of `𝐃_{n+1}` which is not empty) of at
most `2⁴` cubes with `d_{n+1}(X_c) ≤ 15`; and, if `X_c ⊂ Λ`, at a pair of `𝔓_{X_c}` with a representative `(U, A')`:
`Mⁿ(𝐔)` satisfies the hypotheses of `lem:jacobian-factor` at `c` (for every value of the constant `c_um` of that lemma,
when `c_Γ` is small enough; in the form `Mⁿ(𝐔) = e^{iX}W` on the bonds of `B¹(c)`, see `PairTerms4`), `|𝗓_c(𝐔)| ≤ d/3`,
`A'' ↦ 𝗓_c(e^{ia₀A''}U)` is holomorphic at `A'`, and `𝗓_c` is invariant under the gauge transformations with values in
`G`;

(ii) for every polymer `X ⊂ Λ` of `π_{n+1}`: `𝖤^d(X)` takes the same value at two quadruples admissible for `𝔔_{ΓX}` on
`X⁻` with the same configuration and the same second entry at the interior bonds; `𝖤^d(X; q)` is its value at the
quadruple `q₁` of every representative of `q ∈ 𝔓_X`; `𝖤^d(X; ·)` is invariant under the gauge transformations with
values in `G` (at the pairs whose transforms lie in `𝔓_X`) and `𝖹(X; ·)` is invariant; both are holomorphic at a fixed
real part in the `𝔤^c`-valued coordinates `(A', 𝐉)` of the pairs, the pairs near the coordinates of a representative
lying in `𝔓_X`; `|𝖤^d(X; ·)| ≤ C_det e^{-(κ₁-2)d_{n+1}(X)}`, `|𝖹(X; ·)| ≤ 22d(M + 1)⁴`, and `𝖹(X; ·) = 0` unless
`d_{n+1}(X) ≤ 15`.

The constants: `c_Γ ≤ c₀`, `c₀` depending on `L` and `G` (the thresholds of `lem:unit-local-field` and
`lem:jacobian-factor` through `moved_frame_small`), as `def:unit-walks` chooses `c_Γ` with `(20 + C_av)c_Γ ≤ c_um`;
`R ≥ 3` (the cube of the walks at a bond, `cube_of_ball`).

Deviations from the core, each recorded in the module documentation where it arises: the invariance of `𝖤^d(X; ·)` is
stated at the pairs whose transforms lie in `𝔓_X` (the closedness of `𝔓_X` under these transformations, the remark
after `def:pair-space`, is not formalised); the holomorphy is stated in the coordinates `(A', 𝐉)` at a fixed real part,
not in the ambient manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` (which needs `G^c` embedded, FINDINGS F212). Part (iii) (grid maps)
is `pair_terms_iii` (`PairTerms15`).
* `PairTermsStatement`, `pair_terms`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity RetainedUnit
  RetainedSmallField PairConcrete WalkFamilies MultiscaleAverages RetainedGauge BlockFormDirichlet
  RetainedVariational LatticePaths

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`lem:pair-terms`**, parts (i) and (ii) (see the module documentation). -/
def PairTermsStatement (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ L₀ : ℕ, 28 ≤ L₀ →
  -- (i): `Mⁿ(𝐔)` satisfies the hypotheses of `lem:jacobian-factor` at `c`, for every value of `c_um`
  (∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (P : Setting), P.S.L = L₀ → P.cGam ≤ c₀ → 3 ≤ P.S.R →
    ∀ (c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1))),
      Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) ⊆ P.S.Ω (P.n + 1) →
    ∀ (q : PairOn (N := N) P.S (Xc P.S P.n (levelPoint P.S (P.n + 1) c.2))),
      q ∈ space hG P (Xc P.S P.n (levelPoint P.S (P.n + 1) c.2)) →
    ∃ (W : Config N (nn (hS P.S) P.S.mT P.S.k P.n)) (X : Form1 N (nn (hS P.S) P.S.mT P.S.k P.n)) (α ξ : ℝ),
      LatticeKappa.IsGField G W ∧ 0 ≤ α ∧ 0 ≤ ξ ∧ α + ξ ≤ ε ∧
      (∀ μ' ν' z, z ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        z + unit _ μ' ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        z + unit _ ν' ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        z + unit _ μ' + unit _ ν' ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        hs (((plaq W μ' ν' z : GLN) : Mat) - 1) ≤ α) ∧
      (∀ ν z, z ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        z + unit _ ν ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        X ν z ∈ G.lieC ∧ ‖X ν z‖ ≤ ξ) ∧
      ∀ ν z, BondBc (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) c.1 ν z →
        Vq (hS P.S) P.S.mT P.S.k (pairConfig P.S q) P.n ν z = AverageHolo.moveC W X ν z) ∧
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (P : Setting), P.S.L = L₀ → P.cGam ≤ c₀ → 3 ≤ P.S.R → ∀ (D : DetData P G),
  -- (i): the sets `X_c` and the numbers `𝗓_c`
  (∀ c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1)),
    IsLocDomain P.S (P.n + 1) (Xc P.S P.n (levelPoint P.S (P.n + 1) c.2)) ∧
    (Xc P.S P.n (levelPoint P.S (P.n + 1) c.2)).Nonempty ∧
    (∀ C : Finset (Tor (ellT P.S.L P.S.mT)), (∀ d ∈ C, d ∈ nearCentres (ellT P.S.L P.S.mT)
      (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) (gridSide P.S (P.S.L ^ P.S.mM) P.n) (levelPoint P.S (P.n + 1) c.2)) →
      C.card ≤ 16) ∧
    linearSize P.S (P.n + 1) (Xc P.S P.n (levelPoint P.S (P.n + 1) c.2)) ≤ 15 ∧
    (Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) ⊆ D.Λ →
      ∀ (q : PairOn (N := N) P.S (Xc P.S P.n (levelPoint P.S (P.n + 1) c.2))) (C : RepC hG P q),
        ‖zc hG P c (pairConfig P.S q)‖ ≤ (Module.finrank ℝ (JacReal.VR hG) : ℝ) / 3 ∧
        AnalyticAt ℂ (fun A'' => zc hG P c (AverageHolo.moveC
          (supportedConfigValue P.S (fineSet P.S (Xc P.S P.n (levelPoint P.S (P.n + 1) c.2))) C.r.U)
          (aC P.S • formValue P.S (Xc P.S P.n (levelPoint P.S (P.n + 1) c.2)) A''))) C.r.A' ∧
        ∀ w : Site (SequenceAverages.N0 P.S) → GLN, (∀ x, w x ∈ G.carrier) →
          zc hG P c (pairConfig P.S (gaugePair P.S w q)) = zc hG P c (pairConfig P.S q))) ∧
  -- (ii)
  ∀ X : Set (Tor (ellT P.S.L P.S.mT)), X ⊆ D.Λ → IsLocDomain P.S (P.n + 1) X → X.Nonempty →
    -- the function of the pair
    (∀ Φ Φ' : Quad P.T N, WalkFamilies.VOk G Φ → WalkFamilies.VOk G Φ' →
      WalkFamilies.Admissible P.hD P.RW (P.Q G) (Xminus P.T X) Φ →
      WalkFamilies.Admissible P.hD P.RW (P.Q G) (Xminus P.T X) Φ' →
      Φ'.U = Φ.U → (∀ μ x, IsInteriorBond P.S (fineSet P.S X) μ x → Φ'.J μ x = Φ.J μ x) →
      Ed hG P.hmn D.ω D.K D.Sset (P.cen X) Φ' = Ed hG P.hmn D.ω D.K D.Sset (P.cen X) Φ) ∧
    (∀ (q : PairOn (N := N) P.S X) (C : RepC hG P q),
      EdPair hG P D.ω D.K D.Sset X q = Ed hG P.hmn D.ω D.K D.Sset (P.cen X) C.r.q1) ∧
    -- the invariance
    (∀ q ∈ space hG P X, ∀ w : Site (SequenceAverages.N0 P.S) → GLN, (∀ x, w x ∈ G.carrier) →
      gaugePair P.S w q ∈ space hG P X →
      EdPair hG P D.ω D.K D.Sset X (gaugePair P.S w q) = EdPair hG P D.ω D.K D.Sset X q) ∧
    (∀ q ∈ space hG P X, ∀ w : Site (SequenceAverages.N0 P.S) → GLN, (∀ x, w x ∈ G.carrier) →
      ZPair hG P X (gaugePair P.S w q) = ZPair hG P X q) ∧
    -- the holomorphy
    (∀ (q : PairOn (N := N) P.S X) (C : RepC hG P q),
      (∀ᶠ z in 𝓝 C.coord, mkPair hG P.S C.r.U z ∈ space hG P X) ∧
      AnalyticAt ℂ (fun z => EdPair hG P D.ω D.K D.Sset X (mkPair hG P.S C.r.U z)) C.coord ∧
      AnalyticAt ℂ (fun z => ZPair hG P X (mkPair hG P.S C.r.U z)) C.coord) ∧
    -- the bounds
    (∀ q ∈ space hG P X,
      ‖EdPair hG P D.ω D.K D.Sset X q‖ ≤ D.Cdet hG * Real.exp (-(D.κ₁ - 2) * linearSize P.S (P.n + 1) X) ∧
      ‖ZPair hG P X q‖ ≤ 22 * (Module.finrank ℝ (JacReal.VR hG) : ℝ) * ((P.S.L ^ P.S.mM : ℕ) + 1 : ℝ) ^ 4) ∧
    ∀ q : PairOn (N := N) P.S X, 15 < linearSize P.S (P.n + 1) X → ZPair hG P X q = 0

/-- **`lem:pair-terms`**, parts (i) and (ii). -/
theorem pair_terms {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hN : 1 ≤ N) : PairTermsStatement G hG := by
  intro L₀ hL₀
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain ⟨c₀, hc₀, hF⟩ := zc_frame (hG := hG) hGc hN L₀ hL₀ hε
    refine ⟨c₀, hc₀, fun P hPL hcG hR3 c hXΩ q hq => ?_⟩
    obtain ⟨C⟩ := hq
    have hself : levelPoint P.S (P.n + 1) c.2 ∈ Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) :=
      Xc_ball P.n _ _ (by rw [dist_self]; exact (gridSide_pos P.S P.S.mM P.n).le)
    obtain ⟨W, X, α, ξ, hW, hα, hξ, hαξ, hpl, hX, -, hev⟩ := hF P hPL hcG hR3 hXΩ (Xc_cubeUnion P.n _) c
      (Or.inl (hXΩ hself)) (fun z hz => Xc_ball P.n _ z hz) q C (fun _ : ℂ => pairConfig P.S q) 0
      (fun _ _ => analyticAt_const) rfl
    exact ⟨W, X 0, α, ξ, hW, hα, hξ, hαξ, hpl, hX, hev.self_of_nhds⟩
  rcases Nat.lt_or_ge L₀ 29 with h28 | hL₀'
  · -- `L` is odd, so that no setting has `L = 28`
    refine ⟨1, one_pos, fun P hPL _ _ _ => absurd hPL ?_⟩
    obtain ⟨r, hr⟩ := P.S.L_odd
    omega
  obtain ⟨c₁, hc₁, hZ⟩ := zc_props (hG := hG) hGc hconn hN L₀ hL₀'
  obtain ⟨c₂, hc₂, hZP⟩ := zpair_props (hG := hG) hGc hconn hN L₀ hL₀'
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun P hPL hcG hR3 D => ⟨fun c => ?_, fun X hXΛ hXd hne => ?_⟩⟩
  · have hL4 : 4 ≤ P.S.L := by have := P.hL; omega
    have hn1 : P.n + 1 ≤ P.S.k := by have := P.hn; omega
    obtain ⟨hdom, hnonempty⟩ := Xc_isLocDomain hL4 hn1 (levelPoint P.S (P.n + 1) c.2)
    refine ⟨hdom, hnonempty, fun C hC => Xc_card hL4 hn1 _ C hC, Xc_linearSize hL4 hn1 _, fun hΛ q C => ?_⟩
    have hXΩ := hΛ.trans D.hΛO
    have hself : levelPoint P.S (P.n + 1) c.2 ∈ Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) :=
      Xc_ball P.n _ _ (by rw [dist_self]; exact (gridSide_pos P.S P.S.mM P.n).le)
    exact hZ P hPL (hcG.trans (min_le_left _ _)) hR3 hXΩ (Xc_cubeUnion P.n _) c (Or.inl (hXΩ hself))
      (fun z hz => Xc_ball P.n _ z hz) q C
  · have hZc : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) X := hXd.isCubeUnion
    have hXΩ : X ⊆ P.S.Ω (P.n + 1) := hXΛ.trans D.hΛO
    have hcG₂ : P.cGam ≤ c₂ := hcG.trans (min_le_right _ _)
    refine ⟨fun Φ Φ' hO hO' hΦ hΦ' hU hJ => ?_, fun q C => EdPair_eq hGc hconn D.hSE D.Sset hXΩ hZc C,
      fun q hq w hw hqw => EdPair_gauge hGc hconn D hXΛ hZc hq w hw hqw, fun q hq w hw => ?_,
      fun q C => ⟨?_, EdPair_analyticAt hGc hconn D hXΛ hZc C,
        ZPair_analyticAt C (hZP P hPL hcG₂ hR3 hXΩ q C).2.1⟩,
      fun q hq => ⟨EdPair_bound hGc hconn D hXΛ hXd hne hq, ?_⟩, fun q h => ZPair_eq_zero h q⟩
    · refine Ed_congr_second hG P.hmn D.hSE D.Sset (P.cen X) (walks_sub_Xminus hZc) hO hO' hΦ hΦ' hU
        fun μ x hx => ?_
      exact hJ μ x (P.interior_cen hZc hx)
    · obtain ⟨C⟩ := hq
      exact (hZP P hPL hcG₂ hR3 hXΩ q C).2.2 w hw
    · exact (space_eventually hGc hconn C).mono fun z ⟨C', _⟩ => ⟨C'⟩
    · obtain ⟨C⟩ := hq
      exact (hZP P hPL hcG₂ hR3 hXΩ q C).1

end PairTerms
end CoreLean
