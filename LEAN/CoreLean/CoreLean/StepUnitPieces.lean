module

public import CoreLean.US15f7
public import CoreLean.LR5
public import CoreLean.ULPF
public import CoreLean.P3Y
public import CoreLean.P3V0
public import CoreLean.P3V2b
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # The walk families of the unit lattice at a step: the families of one sequence

The objects of `def:fluctuation-activities`(iii) are formed from the families of `lem:unit-form-walks`(i),
`lem:unit-second-entry`(ii), (iii) and `lem:unit-inverse-walks`(iv) on the walk sequence of a step, with the numbers
of `thm:unit-lattice`(v), and from the positivity of `lem:unit-localised-positivity`(i).
* `UnitPieces`: these families for one set `S` of bonds, on the local domains `𝔔_{ΓX}`, with their properties;
* `ULPiBody`: the body of `lem:unit-localised-positivity`(i) after its constants;
* `unit_pieces_perS`: `UnitPieces` on one sequence, from the bodies of the lemmata (as `ulv_perS`). -/

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Families

variable {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}

set_option hygiene false in
local notation "WT" => walkSeq S n mw hmw hC

variable {hM : 12 ≤ (WT).L ^ (WT).mM} {hR : 12 * (WT).L ≤ (WT).R}

/-- The walks of the family of `Γ_S(𝐔, 0)` of `lem:unit-form-walks`(i). -/
abbrev stωF {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] (RW RX : ℕ) (hRW2 : 2 ≤ RW)
    (hRXW : RX ≤ RW) := ufwW hD hRXW (ulvωY hD RW hRW2)

/-- The terms of the family of `Γ_S(𝐔, 0)` of `lem:unit-form-walks`(i). -/
abbrev stKF {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW) (γbF : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :=
  ufwK hG hD hRXW γbF (ulvωY hD RW hRW2) (ulvKY hG hD hme heM RW hRW2) Sb

/-- The walks of the family of `(x + Γ_S(𝐔, 0))^{-1}` of `lem:unit-inverse-walks`(iv). -/
abbrev stω₀ {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] (RW RX : ℕ) (hRW2 : 2 ≤ RW)
    (hRXW : RX ≤ RW) := uipW hD (stωF hD RW RX hRW2 hRXW) (RW - 20 * (WT).L)

/-- The terms of the family of `(x + Γ_S(𝐔, 0))^{-1}` of `lem:unit-inverse-walks`(iv). -/
abbrev stK₀ {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW) (ccube cE cGam cGam'U γbF : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :=
  uipKR hG hD (QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam'U)
    (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb) (stωF hD RW RX hRW2 hRXW) (RW - 20 * (WT).L)
    {c : LBond (WT) | c ∈ sBondSet S n Sb}

/-- The families of `lem:unit-second-entry` at the step. -/
abbrev stFU {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW) (γbU : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) : USEFams (N := N) mw hmw hC hD RW :=
  useAtFams mw hmw hC hG hD hme heM RW RX hRW2 hRXW Sb γbU

/-- The walks of the family of `(x + Γ_S(𝐔, 𝐉))^{-1}` of `lem:unit-second-entry`(iii). -/
abbrev stω₁ {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW) (γbU : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :=
  Sum.elim (stω₀ hD RW RX hRW2 hRXW) (prodW (stω₀ hD RW RX hRW2 hRXW)
    (serW (prodW (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω (stω₀ hD RW RX hRW2 hRXW))))

/-- The terms of the family of `(x + Γ_S(𝐔, 𝐉))^{-1}` of `lem:unit-second-entry`(iii). -/
abbrev stK₁ {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW) (ccube cE cGam cGam'U γbF γbU : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (x : ℝ) :=
  Sum.elim (stK₀ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF Sb x)
    (prodK (ω := stω₀ hD RW RX hRW2 hRXW)
      (ω' := serW (prodW (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω (stω₀ hD RW RX hRW2 hRXW)))
      (stK₀ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF Sb x)
      (serK (ω := prodW (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω (stω₀ hD RW RX hRW2 hRXW))
        (prodK (ω := (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω) (ω' := stω₀ hD RW RX hRW2 hRXW)
          (fun ι Φ => -(stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K ι Φ)
          (stK₀ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF Sb x))))

/-- The good quadruples of the unit-lattice families. -/
def stGood {G : GaugeGroup N} {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ)
    (𝔔 : DomFamily (S := WT) (hM := hM) (hR := hR) (N := N)) (aw : ℝ) (Φ : Quad (WT) N) : Prop :=
  Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G (WT) ΩD aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC

/-- The coordinate settings at a quadruple. -/
def stσ {G : GaugeGroup N} {rM : ℝ} (Φ : Quad (WT) N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) : Prop :=
  σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)

open Classical in
/-- **The families of the unit lattice on the walk sequence of a step** for a set `S` of bonds (see the module
documentation). -/
structure UnitPieces {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW)
    (ccube cE cGam cGam' cGam'U γ β aw rM γr γbF γbU CU δU CD δI CinvU γf : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) : Prop where
  /-- the family of `Y = Qh²·G·Q^*h̄²` of `lem:block-inverse-walks`, from which the family of `Γ_S(𝐔, 0)` is formed -/
  famY : ∃ (BY δY : ℝ) (b : TripleIdx (walkZ hD RW) (fun ι => (gwsW hD 2 two_le_two_nat ι).lift hRW2) (walkZ hD RW) → ℝ),
    0 ≤ δY ∧ IsWalkFamily G (dataKind (WT)) (dataKind (WT)) (Qu (hM := hM) (hR := hR) (N := N) G ccube) BY 2 δY
      (ulvωY hD RW hRW2) b (ulvKY hG hD hme heM RW hRW2)
  /-- the family of `Γ_S(𝐔, 0)` on the larger local domains `𝔔_Γ(c_E, c_Γ)` of `lem:unit-form-walks` -/
  famF₀ : ∃ b, IsWalkFamily G (dataKind (WT)) (dataKind (WT)) (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam)
    CU 0 δU (stωF hD RW RX hRW2 hRXW) b (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb)
  /-- the walks have radii at most `2` or equal to `R_X` (`lem:unit-form-walks`(i)) -/
  radF : ∀ ι, ∀ c ∈ (stωF hD RW RX hRW2 hRXW ι).cubes, c.2 ≤ 2 ∨ c.2 = RX
  /-- the coordinate settings exist and the family is an expansion of `Γ_S(𝐔, 0)` at the quadruples on the larger local
  domains `𝔔_Γ` of `lem:unit-form-walks`(i) -/
  expF₀ : ∀ Φ, Admissible hD RW (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) Set.univ Φ →
    WalkConfig G (WT) ΩD aw Φ.U →
    (∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, stσ Φ σ) ∧
    ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, stσ Φ σ →
      IsWalkExpansion (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb) Φ (GammaS hG S n ΩD Φ.U 0 σ Sb)
  cG'_le : cGam' ≤ cGam'U
  /-- the family of `Γ_S(𝐔, 0)` -/
  famF : ∃ b, IsWalkFamily G (dataKind (WT)) (dataKind (WT))
    (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) CU 0 δU (stωF hD RW RX hRW2 hRXW) b
    (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb)
  restrF : ∀ ι Φ, (restrS S n Sb).comp (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb ι Φ) =
      stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb ι Φ ∧
    (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb ι Φ).comp (restrS S n Sb) = stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb ι Φ
  lieF : ∀ ι Φ, PresLie G (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb ι Φ)
  expF : ∀ Φ, stGood (G := G) hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) aw Φ →
    (∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, stσ Φ σ) ∧
    ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, stσ Φ σ →
      IsWalkExpansion (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb) Φ (GammaS hG S n ΩD Φ.U 0 σ Sb)
  /-- the family of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` -/
  famD : ∃ b, IsWalkFamily G (dataKind (WT)) (dataKind (WT))
    (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) CD 0 δI
    (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω b (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K
  restrD : ∀ ι Φ, (restrS S n Sb).comp ((stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K ι Φ) =
      (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K ι Φ ∧
    ((stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K ι Φ).comp (restrS S n Sb) =
      (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K ι Φ
  lieD : ∀ ι Φ, PresLie G ((stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K ι Φ)
  expD : ∀ Φ, stGood (G := G) hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) aw Φ →
    ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, stσ Φ σ →
      IsWalkExpansion (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K Φ
        (GammaS hG S n ΩD Φ.U Φ.J σ Sb - GammaS hG S n ΩD Φ.U 0 σ Sb)
  /-- the family of `(x + Γ_S(𝐔, 𝐉))^{-1}` -/
  famK : ∃ b, ∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind (WT)) (dataKind (WT))
    (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) (2 * CinvU) 0 δI
    (stω₁ hG hD hme heM RW RX hRW2 hRXW γbU Sb) b
    (stK₁ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU Sb x)
  contK : ∀ j Φ, ContinuousOn
    (fun x => stK₁ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU Sb x j Φ) (Set.Icc 0 γr)
  lieK : ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ j Φ, PresLie G
    (stK₁ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU Sb x j Φ)
  expK : ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ,
    stGood (G := G) hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) aw Φ →
    ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, stσ Φ σ →
    ∃ Inv : (LBond (WT) → Mat) →L[ℂ] (LBond (WT) → Mat), Inv = (restrS S n Sb).comp (Inv.comp (restrS S n Sb)) ∧
      (∀ μ : LBond (WT) → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
        ((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n ΩD Φ.U Φ.J σ Sb :
          (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat)) (Inv μ) = restrS S n Sb μ ∧
        Inv (((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n ΩD Φ.U Φ.J σ Sb :
          (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat)) μ) = restrS S n Sb μ) ∧
      IsWalkExpansion (stK₁ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU Sb x) Φ Inv
  /-- the positivity of the partial sums (`lem:unit-localised-positivity`(i)) -/
  pos : ∀ (Y : Set (Site (SequenceAverages.N0 (WT)))),
    (∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      (ulpSq S mw hmw hC Sb q).Nonempty → enl q (RW + 9) ⊆ Y) →
    ∀ (J : Set (ufwIdx hD hRXW (ulvωY hD RW hRW2))) (J' : Set (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).I),
    (∀ ι ∈ J, (stωF hD RW RX hRW2 hRXW ι).X ⊆ Y) →
    (∀ κ ∈ J', ((stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω κ).X ⊆ Y) →
    (∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      (ulpSq S mw hmw hC Sb q).Nonempty →
      ∀ ι, (stωF hD RW RX hRW2 hRXW ι).X ⊆ enl q (RW - 20 * (WT).L) → ι ∈ J) →
    ∀ Φ : Quad (WT) N, Admissible hD RW
      (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) Y Φ →
      Summable (fun ι : J => stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb ι.1 Φ) ∧
      Summable (fun κ : J' => (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K κ.1 Φ) ∧
      ∀ μ : LBond (WT) → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ ulpS S mw hmw hC Sb → μ c = 0) →
        3 / 8 * γf * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ ulpS S mw hmw hC Sb),
          ntr ((μ c)ᴴ * ((∑' ι : J, stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb ι.1 Φ) +
            ∑' κ : J', (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K κ.1 Φ) μ c)).re

end Families

open Classical in
/-- The body of `UnitLocalisedPositivityStatementT`(i) after its constants. -/
def ULPiBody {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (rMax β ccube cE cGam CU δU aw : ℝ)
    (m₀ e₀ mw M₁ R₁ : ℕ) (Mst ϱb cGam' : ℝ) : Prop :=
  let RX := 50 * R₀.L
  let RW := 200 * R₀.L
  let γf : ℝ := ((120 : ℝ) * 2 ^ 17 * (R₀.L : ℝ) ^ 16)⁻¹
  let c1 := fun (α δ : ℝ) => (R₀.toContSeq).c1 α δ
  let ND := countND RW
  let γr := max (4 * Real.sqrt N * ND * CU * c1 (1 / 2) (2 * δU) + 1)
    (2 * c1 (1 / 2) (δU / 2) * countN2 R₀.L RW * CU)
  let κU := Real.sqrt N * ND * CU + 2 * γr + 1
  let θU := min (δU / 4) (γf * δU / (24 * κU * c1 (1 / 2) (δU / 2)))
  ∀ rM : ℝ, 0 < rM → rM ≤ rMax →
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R → M₁ ≤ S.L ^ S.mM →
    6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    S.Ω (n + 2) = ∅ → (oldSeq S n).IsWide (Set.univ : Set (Tor (ellT S.L S.mT))) →
  ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
  let T := walkSeq S n mw' hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {e m' : ℕ}, m' + 1 ≤ e → e + 1 ≤ T.mM →
    WalkSetting R₀ m₀ e₀ mw Mst T e m' → 27 * ((20 + 2 * RW) * T.L) ≤ T.R →
  ∀ {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)],
  let Mw : ℝ := (T.L : ℝ) ^ T.mM
  4 * Real.sqrt N * ND * CU * c1 (1 / 2) (δU / 2) * Real.exp (-(11 * δU * Mw)) ≤ γf / 8 →
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
  let 𝔔 := QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam
  let 𝔔' := QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam'
  let E := LBond T → Mat
  let R := restrS S n Sb
  let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
    σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
      (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
  let KΓ := RW - 20 * T.L
  let Sq := fun q : Cube T hM hR => {c : LBond T |
    (∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) ∧ cm c ∈ enl q 0}
  ∀ {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad T N → E →L[ℂ] E),
    -- the family of `lem:unit-form-walks`(i), (ii)
    IsLocalDomains G 𝔔 →
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 CU 0 δU ω b K →
    (∀ ι (Φ Φ' : Quad T N), Φ.U = Φ'.U → K ι Φ = K ι Φ') →
    (∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ 2 ∨ c.2 = RX) →
    (∀ ι Φ, R.comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp R = K ι Φ) →
    (∀ ι Φ, (projD hG T).comp (K ι Φ) = K ι Φ) →
    (∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∃ σ, goodσ Φ σ) ∧
      ∀ σ, goodσ Φ σ → IsWalkExpansion K Φ (GammaS hG S n ΩD Φ.U 0 σ Sb)) →
    (∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(δU * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) →
    (∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n →
      (Sq q).Nonempty → ∀ ι, ¬ (ω ι).X ⊆ enl q KΓ → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ →
        ∀ c ∈ Sq q, ∀ c' ∈ Sq q, ∀ Z,
          ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * Mw)) *
            Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) →
  -- the family of `lem:unit-second-entry`(ii) on `𝔔_{ΓX} ⊂ 𝔔_Γ, 𝔔'_Γ`, with `δ_I ≤ θ_U`
  ∀ (𝔔X : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)), (∀ q r, 𝔔X q r ⊆ 𝔔 q r) →
    (∀ q r, 𝔔X q r ⊆ 𝔔' q r) →
  ∀ {I' : Type} (ω' : I' → RWalk hD RW) (b' : I' → ℝ) (K' : I' → Quad T N → E →L[ℂ] E) (CIγ δI : ℝ),
    0 ≤ CIγ → 0 < δI → δI ≤ θU → IsWalkFamily G (dataKind T) (dataKind T) 𝔔X CIγ 0 δI ω' b' K' →
  -- `eq:localised-positivity-conditions`, with `C_hL = C_{pu}L²·L`
  96 * Real.sqrt N * ND ^ 2 * (Cpu R₀.L * (R₀.L : ℝ) ^ 2 * R₀.L) ^ 2 * CU * c1 (1 / 2) (δU / 2) ≤
    γf * δU ^ 2 * Mw ^ 2 →
  32 * Real.sqrt N * ND * CIγ * c1 (1 / 2) δI ≤ γf →
  (R₀.toContSeq).r1 (1 / 2) (δI / 4) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
  -- (i)
  (∀ (Y : Set (Site (SequenceAverages.N0 T))),
    (∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n → (Sq q).Nonempty →
      enl q (RW + 9) ⊆ Y) →
    ∀ (J : Set I) (J' : Set I'), (∀ ι ∈ J, (ω ι).X ⊆ Y) → (∀ κ ∈ J', (ω' κ).X ⊆ Y) →
    (∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n → (Sq q).Nonempty →
      ∀ ι, (ω ι).X ⊆ enl q KΓ → ι ∈ J) →
    ∀ Φ : Quad T N, Admissible hD RW 𝔔X Y Φ →
      Summable (fun ι : J => K ι.1 Φ) ∧ Summable (fun κ : J' => K' κ.1 Φ) ∧
      (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ ulpS S mw' hmw hC Sb → μ c = 0) →
        3 / 8 * γf * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ ulpS S mw' hmw hC Sb),
          ntr ((μ c)ᴴ * ((∑' ι : J, K ι.1 Φ) + ∑' κ : J', K' κ.1 Φ) μ c)).re))

open Classical in
/-- **The families of the unit lattice on one sequence** (see the module documentation). -/
theorem unit_pieces_perS {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) {β rM rMax : ℝ} (hrM : 0 < rM)
    (hrMmax : rM ≤ rMax) {m₁ m₃ m₀F m₀I m₀U m₀P e₁ e₃ e₀F e₀I e₀U e₀P mw₁ mw₃ mwF mwI mwU mwP n0 nI0 nBs nBp nI1 nI2 nP M₁ R₁ M₁P R₁P : ℕ}
    {MstF MstI MstU Mst₃ MstP ϱb ϱbP γbU cGam'P rMaxP : ℝ} {aw₁ cw₁ Bsf Bw δsf δ₁ cL cwL Clf Cu : ℝ} {mM : ℕ}
    {ccube cE cGam cGam' cEF cGamF cGam'U aw δ₀ γb θΓ Cent CU δU Ch CI γU δD : ℝ}
    {γf γr κU θU CΓU CinvU AU CY K1 A KI AI : ℝ}
    (hWS : WSBody hG R₀ β 2 two_le_two_nat m₁ e₁ mw₁ aw₁ cw₁ Bsf Bw δsf)
    (hLUS : LUBody hG R₀ β δ₁ m₃ e₃ mw₃ Mst₃ cL cwL Clf mM Cu)
    (hF : UFW2Body hG R₀ β ccube rM aw δ₀ m₀F e₀F mwF MstF cEF γb θΓ Cent cGamF CU δU)
    (hI : UIW3Body hG R₀ rMax β ccube cE cGam CU δU aw m₀I e₀I mwI M₁ R₁ MstI ϱb Ch cGam'U)
    (hUm : USE2mBody hG R₀ β CinvU θU γr m₀U e₀U mwU MstU γbU (50 * R₀.L) (200 * R₀.L)
      (two_le_200L R₀) (by omega) ccube cE cGam cGam' aw
      (min δD θU / 2 ^ 24) mM CI γU)
    (hP : ULPiBody hG R₀ rMaxP β ccube cE cGam CU δU aw m₀P e₀P mwP M₁P R₁P MstP ϱbP cGam'P) (hrMP : rM ≤ rMaxP)
    (hClf : 0 ≤ Clf) (hBw : 0 ≤ Bw) (hδ₀ : 0 < δ₀) (hcc2 : ccube ≤ cw₁) (hcc3 : ccube ≤ cL)
    (hcc4 : ccube ≤ 1 / 256) (ha2 : aw ≤ aw₁) (hδ₀1 : δ₀ ≤ δ₁) (hδG : δ₀ / 4 ≤ δsf / 2 ^ 17)
    (hcE1 : cE ≤ cEF) (hcE3 : cE ≤ ccube) (hcG1 : cGam ≤ cGamF) (hcG3 : cGam ≤ cE) (hcG'1 : cGam' ≤ cGam'U) (hcG'P : cGam' ≤ cGam'P)
    (hδI : 0 < min δD θU / 2 ^ 24) (hDθ : min δD θU / 2 ^ 24 ≤ θU)
    (hCU : 0 ≤ CU) (hδU : 0 < δU) (hγb : 0 < γb) (hCI : 0 ≤ CI) (hγU : 0 < γU) (hγf : 0 < γf)
    (hCinvU : 0 ≤ CinvU)
    (hγfdef : γf = ((120 : ℝ) * 2 ^ 17 * (R₀.L : ℝ) ^ 16)⁻¹)
    (hγrdef : γr = max (4 * Real.sqrt N * countND (200 * R₀.L) * CU * (R₀.toContSeq).c1 (1 / 2) (2 * δU) + 1)
      (2 * (R₀.toContSeq).c1 (1 / 2) (δU / 2) * countN2 R₀.L (200 * R₀.L) * CU))
    (hκUdef : κU = Real.sqrt N * countND (200 * R₀.L) * CU + 2 * γr + 1)
    (hθUdef : θU = min (δU / 4) (γf * δU / (24 * κU * (R₀.toContSeq).c1 (1 / 2) (δU / 2))))
    (hCΓUdef : CΓU = 16 * Real.sqrt N / γf)
    (hCinvUdef : CinvU = CΓU * (1 + (R₀.toContSeq).c1 (1 / 4) (θU / 4)))
    (hAUdef : AU = N * CU + (1 + Real.sqrt N))
    (hCYdef : CY = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 8) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 4) *
      R₀.L * countN2 R₀.L (200 * R₀.L) ^ 2 * Clf ^ 2 * (2 * Bw))
    (hK1 : 0 ≤ K1) (hK1def : K1 = 4 * (R₀.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N *
      ((R₀.L : ℝ) ^ 7 * (countND (200 * R₀.L) * CY))))
    (hA : 0 ≤ A) (hAdef : A = (R₀.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 R₀.L (200 * R₀.L) *
      (8 * (R₀.toContSeq).c1 (1 / 4) θΓ * (R₀.L : ℝ) ^ (2 : ℤ).natAbs * countN2 R₀.L (200 * R₀.L) * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (R₀.L : ℝ) ^ 2) * (Cpu R₀.L * (R₀.L : ℝ) ^ 2) * R₀.L))
    (hKI : 0 ≤ KI) (hKIdef : KI = 4 * Real.sqrt N * countND (200 * R₀.L) * CU * (R₀.toContSeq).c1 (1 / 2) (δU / 2))
    (hAI : 0 ≤ AI) (hAIdef : AI = (R₀.toContSeq).c1 (1 / 2) (θU / 4) * countN2 R₀.L (200 * R₀.L) *
      (8 * (R₀.toContSeq).c1 (1 / 4) θU * countN2 R₀.L (200 * R₀.L) * CΓU * AU * Ch * R₀.L))
    (hn0 : ∀ S : SeqDom, S.L = R₀.L → n0 ≤ S.mM → 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      LargeFor (S := S) δ₀)
    (hnBs : ∀ S : SeqDom, S.L = R₀.L → nBs ≤ S.mM → 16 * K1 / (δ₀ * γb) ≤ (S.L : ℝ) ^ S.mM)
    (hnBp : ∀ S : SeqDom, S.L = R₀.L → nBp ≤ S.mM → 36 * A / δ₀ ≤ (S.L : ℝ) ^ S.mM)
    (hnI0 : ∀ S : SeqDom, S.L = R₀.L → nI0 ≤ S.mM → 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      LargeFor (S := S) (min δD θU / 2 ^ 24))
    (hnP : ∀ S : SeqDom, S.L = R₀.L → nP ≤ S.mM → 96 * Real.sqrt N * countND (200 * R₀.L) ^ 2 *
      (Cpu R₀.L * (R₀.L : ℝ) ^ 2 * R₀.L) ^ 2 * CU * (R₀.toContSeq).c1 (1 / 2) (δU / 2) / (γf * δU ^ 2) ≤ (S.L : ℝ) ^ S.mM)
    (hnI1 : ∀ S : SeqDom, S.L = R₀.L → nI1 ≤ S.mM → 8 * KI / (11 * δU * γf) ≤ (S.L : ℝ) ^ S.mM)
    (hnI2 : ∀ S : SeqDom, S.L = R₀.L → nI2 ≤ S.mM → 4 * AI / δU ≤ (S.L : ℝ) ^ S.mM) :
    ∀ γ : ℝ, 0 < γ → γ ≤ γU →
      32 * Real.sqrt N * countND (200 * R₀.L) * (CI * γ) * (R₀.toContSeq).c1 (1 / 2) (min δD θU / 2 ^ 24) ≤ γf →
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R → M₁ + M₁P ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → 6 * S.L * R₁P * M₁P ≤ S.R * S.L ^ S.mM →
      max ϱb ϱbP ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
      S.Ω (n + 2) = ∅ → (oldSeq S n).IsWide (Set.univ : Set (Tor (ellT S.L S.mT))) →
    ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
    (walkSeq S n mw' hmw hC).mM = mM →
    ∀ (hM : 12 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM)
      (hR : 12 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R) {e m' : ℕ}
      (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw' hmw hC).mM),
      WalkSetting R₀ (m₁ + m₃ + m₀F + m₀I + m₀U + m₀P) (e₁ + e₃ + e₀F + e₀I + e₀U + e₀P)
        (mw₁ + mw₃ + mwF + mwI + mwU + n0 + nBs + nBp + nI1 + nI2 + nI0 + nP + mwP)
        (max (max (max MstF MstI) (max MstU Mst₃)) MstP) (walkSeq S n mw' hmw hC) e m' →
      27 * ((20 + 2 * (200 * R₀.L)) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R →
    ∀ {ΩD : Set (Tor (ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw' hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
    ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
      UnitPieces hG hD hme heM (200 * R₀.L) (50 * R₀.L) (two_le_200L R₀) (by omega) ccube cE cGam cGam' cGam'U γ β aw rM
        γr γb γbU CU δU (CI * γ) (min δD θU / 2 ^ 24) CinvU γf Sb := by
  intro γ hγ hγU' hγP S n hSL hn hR12 hM1' hR1 hR1P hϱ' h10 hΩ2 hWide mw' hmw hC hTm hM hR e m' hme heM hWSv hsep ΩD hD hWD Sb hSb
  have hM1 : M₁ ≤ S.L ^ S.mM := by omega
  have hM1P : M₁P ≤ S.L ^ S.mM := by omega
  have hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_left _ _).trans hϱ'
  have hϱP : ϱbP ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_right _ _).trans hϱ'
  -- the conditions on `M_w` of `lem:unit-localised-positivity`
  have hLI : LargeFor (S := walkSeq S n mw' hmw hC) (min δD θU / 2 ^ 24) :=
    hnI0 _ hWSv.1 (by have := hWSv.2.2.2.2.2.1; omega) hWSv.2.2.2.2.2.2.2.2.1
  have hrI : (R₀.toContSeq).r1 (1 / 2) (min δD θU / 2 ^ 24 / 4) ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    have h := (hLI 2 (by norm_num)).2.1
    rw [r1_congrL hWSv.1, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
    exact h
  have hc2 : 96 * Real.sqrt N * countND (200 * R₀.L) ^ 2 * (Cpu R₀.L * (R₀.L : ℝ) ^ 2 * R₀.L) ^ 2 * CU *
      (R₀.toContSeq).c1 (1 / 2) (δU / 2) ≤
      γf * δU ^ 2 * (((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM) ^ 2 := by
    have h := hnP (walkSeq S n mw' hmw hC) hWSv.1 (by have := hWSv.2.2.2.2.2.1; omega)
    have h1 : (1 : ℝ) ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM :=
      one_le_pow₀ (by exact_mod_cast (walkSeq S n mw' hmw hC).Lpos)
    rw [div_le_iff₀ (by positivity)] at h
    refine h.trans ?_
    rw [mul_comm (γf * δU ^ 2)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h1 two_ne_zero) (by positivity)
  subst hCinvUdef hCΓUdef hθUdef hκUdef hγrdef hAUdef hγfdef
  have hWS0 := hWSv
  obtain ⟨hTL, hT10, he2, hm0, he0, hmwT, h21, hnn, hRM, hMstT⟩ := hWSv
  have hmwW : mw₁ + mw₃ + mwF + mwI + mwU + n0 + nBs + nBp + nI1 + nI2 + nI0 + nP + mwP ≤ (walkSeq S n mw' hmw hC).mM := hmwT
  have hWSF : WalkSetting R₀ m₀F e₀F mwF MstF (walkSeq S n mw' hmw hC) e m' :=
    WalkSetting.mono (by omega) (by omega) (by omega) (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hWS0
  have hWSI : WalkSetting R₀ m₀I e₀I mwI MstI (walkSeq S n mw' hmw hC) e m' :=
    WalkSetting.mono (by omega) (by omega) (by omega) (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) hWS0
  have hWSU : WalkSetting R₀ m₀U e₀U mwU MstU (walkSeq S n mw' hmw hC) e m' :=
    WalkSetting.mono (by omega) (by omega) (by omega) (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hWS0
  have hWS3 : WalkSetting R₀ m₃ e₃ mw₃ Mst₃ (walkSeq S n mw' hmw hC) e m' :=
    WalkSetting.mono (by omega) (by omega) (by omega) (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hWS0
  have hWSP : WalkSetting R₀ m₀P e₀P mwP MstP (walkSeq S n mw' hmw hC) e m' :=
    WalkSetting.mono (by omega) (by omega) (by omega) (le_max_right _ _) hWS0
  have hRW2 : 2 ≤ (200 * R₀.L) := by omega
  have hRW0 : (200 * R₀.L) ≠ 0 := by omega
  have hRWX : (200 * R₀.L) ≠ (50 * R₀.L) := by omega
  have hsep2 : 27 * ((20 + 2 * 2) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R :=
    le_trans (Nat.mul_le_mul_left 27 (Nat.mul_le_mul_right _ (by omega))) hsep
  -- `thm:walk-structure` and `lem:local-units` on the sequence
  obtain ⟨-, -, -, bG, hGf, hGx⟩ :=
    hWS (walkSeq S n mw' hmw hC) hTL hM hR hme heM hT10 he2 (by omega) (by omega) (by omega) h21 hnn hRM hsep2 hD
  have h120 : 120 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mT := le_trans (Nat.mul_le_mul_left 10 hM) hT10.le
  have h16 : (16 : ℝ) ≤ ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT := by
    have h : (120 : ℝ) ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mT := by exact_mod_cast h120
    show (16 : ℝ) ≤ 2 * ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mT
    linarith only [h]
  obtain ⟨-, hii, -⟩ := hLUS (walkSeq S n mw' hmw hC) hTm hM hR hme heM hWS3 h16 (200 * R₀.L) hD Fact.out
  obtain ⟨-, -, -, ⟨bQ, hQf, hxQ⟩, -, ⟨bQs, hQsf, hxQs⟩⟩ := hii (walkZ hD (200 * R₀.L)) (fun _ => rfl)
  -- the expansions of `Q` and `Q^*` cut to `Ω_D`
  have hxQ' := fun Φ : Quad (walkSeq S n mw' hmw hC) N => exp_sigF1
    (E := LBond (walkSeq S n mw' hmw hC) → Matrix (Fin N) (Fin N) ℂ) hD
    (fun Φ => Qseq (walkSeq S n mw' hmw hC) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U) Φ
  have hxQs' := fun Φ : Quad (walkSeq S n mw' hmw hC) N => exp_sigDat
    (E := Form1 N (SequenceAverages.N0 (walkSeq S n mw' hmw hC))) hD
    (fun Φ => QseqStar (walkSeq S n mw' hmw hC) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U) Φ
  -- `M` large for `δ₀`
  have hL0T : LargeFor (S := (walkSeq S n mw' hmw hC)) δ₀ := hn0 (walkSeq S n mw' hmw hC) hTL (by omega) hRM
  have hL1T : (1 : ℝ) ≤ (walkSeq S n mw' hmw hC).L := by exact_mod_cast (walkSeq S n mw' hmw hC).Lpos
  have hlogT : 0 ≤ Real.log (walkSeq S n mw' hmw hC).L := Real.log_nonneg hL1T
  have hBr4 : ((walkSeq S n mw' hmw hC).toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    have h := (hL0T 2 (by norm_num)).1
    rwa [show δ₀ / 2 ^ 2 = δ₀ / 4 by ring] at h
  have hBr8 : ((walkSeq S n mw' hmw hC).toContSeq).r1 (1 / 4) (δ₀ / 8) ≤ (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    have h := (hL0T 3 (by norm_num)).1
    rwa [show δ₀ / 2 ^ 3 = δ₀ / 8 by ring] at h
  have hBlog : 4 * Real.log (walkSeq S n mw' hmw hC).L ≤ δ₀ / 8 * (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    have h := (hL0T 3 (by norm_num)).2.2
    rw [show δ₀ / 8 = δ₀ / 2 ^ 3 by ring]
    linarith
  -- the family of `Y`
  obtain ⟨bY, hYf, hradY, hindY, hexpY⟩ := y_family_perS hG (RW := 200 * R₀.L) (KQ := uaKQ hD) (KQs := uaKQs hD) (ωG := gwsW hD 2 two_le_two_nat)
    (KG := gwsK hme heM hD G hG 2 two_le_two_nat) (two_le_200L R₀) hsep hD hClf hBw hδ₀
    hcc2 hcc3 ha2 hδ₀1 hδG hBr4 hBr8 hBlog hQf (fun q Φ Φ' h => by simp only [uaKQ, h])
    (fun Φ _ => hxQ' Φ) hQsf (fun q Φ Φ' h => by simp only [uaKQs, h])
    (fun Φ _ => hxQs' Φ) hGf (fun Φ h1 h2 => hGx Φ ⟨h1, h2⟩)
  have hMwT : ∀ {k : ℕ} {x : ℝ}, (∀ S : SeqDom, S.L = R₀.L → k ≤ S.mM → x ≤ (S.L : ℝ) ^ S.mM) → k ≤ (walkSeq S n mw' hmw hC).mM →
      x ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM := fun h hk => h (walkSeq S n mw' hmw hC) hTL hk
  have hsmE := mw_bs (S := (walkSeq S n mw' hmw hC)) (N := N) R₀ hTL (200 * R₀.L) hδ₀ hγb hCYdef hK1 hK1def (hMwT hnBs (by omega))
  have hsmP := mw_bp (S := (walkSeq S n mw' hmw hC)) (N := N) R₀ hTL (200 * R₀.L) hδ₀ hCYdef hA hAdef (hMwT hnBp (by omega))
  have hCYT : 0 ≤ ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 4) (δ₀ / 8) * ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 4) (δ₀ / 4) * (walkSeq S n mw' hmw hC).L *
      countN2 (walkSeq S n mw' hmw hC).L (200 * R₀.L) ^ 2 * Clf ^ 2 * (2 * Bw) := by
    have := c1_nonnegS (walkSeq S n mw' hmw hC) (1 / 4) (δ₀ / 8)
    have := c1_nonnegS (walkSeq S n mw' hmw hC) (1 / 4) (δ₀ / 4)
    have : (0 : ℝ) ≤ countN2 (walkSeq S n mw' hmw hC).L (200 * R₀.L) := by unfold countN2; positivity
    positivity
  -- `lem:unit-form-walks` on the sequence, moved to `𝔔_Γ(c_E, c_Γ)`
  obtain ⟨bF, -, hfamF, hindF, hradF, hRF, hπF, hexpF, hentF, hiiF⟩ :=
    hF S n hSL hn hR12 mw' hmw hC hM hR hme heM hWSF hsep hD _ (ulvωY hD (200 * R₀.L) (two_le_200L R₀)) bY
      (ulvKY hG hD hme heM (200 * R₀.L) (two_le_200L R₀)) hCYT hYf hradY hindY hexpY hsmE hsmP Sb hSb
  have hsubQ : ∀ q r Φ, Φ ∈ QGam (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam q r →
      Φ ∈ QGam (hM := hM) (hR := hR) (N := N) G ccube cEF (50 * R₀.L) cGamF q r := fun q r Φ h => qGam_mono G hcE1 hcG1 q r h
  have hloc' := qGam_local (hM := hM) (hR := hR) (N := N) G hG hcE3 (hcE3.trans hcc4) (hcG3.trans (hcE3.trans hcc4)) (50 * R₀.L)
  -- `lem:unit-inverse-walks` on the sequence
  have hMw0 : (0 : ℝ) < ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM := by positivity
  have hsmI := uiw_small1 hKI hδU hγf hMw0 (hMwT hnI1 (by omega))
  have hsmA := uiw_small2 hAI hδU hMw0 (hMwT hnI2 (by omega))
  rw [hKIdef] at hsmI
  obtain ⟨-, hiv⟩ := hI rM hrM hrMmax S n hSL hn hR12 hM1 hR1 hϱ h10 hΩ2 hWide mw' hmw hC hM hR hme heM hWSI hsep hD
    hsmI Sb hSb _ bF _ hloc' (hfamF.mono_dom hsubQ) hindF hradF hRF hπF
    (fun Φ hΦ hWC => hexpF Φ ⟨hΦ.of_sub hsubQ, hWC⟩) (fun ι Φ hΦ => hentF ι Φ (hΦ.of_sub hsubQ))
    (fun q hq hqn hne ι hι Φ hΦ c hc c' hc' Z =>
      (hiiF q hq hqn 0 le_rfl).2.2.2.2.1 hne ι hι Φ (hΦ.of_sub hsubQ) c hc c' hc' Z)
  obtain ⟨b', hfamK, hcontK, hLK, hInvK⟩ := hiv (by
    dsimp only
    refine le_trans (le_of_eq ?_) hsmA
    rw [hAIdef]
    ring)
  -- `lem:unit-second-entry` on the sequence
  have hsub' : ∀ q r Φ, Φ ∈ QGam' (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam (200 * R₀.L) n cGam' q r →
      Φ ∈ QGam' (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam (200 * R₀.L) n cGam'U q r :=
    fun q r Φ h => qGam'_mono G le_rfl le_rfl hcG'1 q r h
  obtain ⟨-, ⟨bD, hfamD, hRD, hLD, hexpD⟩, ⟨bK, hfamK2, hcontK2, hLK2, hInvK2⟩⟩ :=
    hUm γ hγ hγU' (rM := rM) S n hSL hn hR12 mw' hmw hC hTm hM hR hme heM hWSU hsep hD Sb hSb _ _ b' _
      (fun x hx => (hfamK x hx).mono_dom hsub') hcontK
      (fun Φ hΦ hWC σ hσ x hx => (hInvK Φ (hΦ.of_sub hsub') hWC σ hσ).2 x hx)
  have hCIγ0 : 0 ≤ CI * γ := mul_nonneg hCI hγ.le
  have hsubX : ∀ q r Φ, Φ ∈ QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam (200 * R₀.L) n cGam' γ β q r →
      Φ ∈ QGam (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam q r := fun q r Φ h =>
    qGam'_sub_qGam G hRW0 hRWX q r (qGamXT_sub_qGam' q r h)
  have hsubP : ∀ q r Φ, Φ ∈ QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam (200 * R₀.L) n cGam' γ β q r →
      Φ ∈ QGam' (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam (200 * R₀.L) n cGam'P q r := fun q r Φ h =>
    qGam'_mono G le_rfl le_rfl hcG'P q r (qGamXT_sub_qGam' q r h)
  -- the positivity
  have hposP := hP rM hrM hrMP S n hSL hn hR12 hM1P hR1P hϱP h10 hΩ2 hWide mw' hmw hC hM hR hme heM hWSP hsep hD
    hsmI Sb hSb _ bF _ hloc' (hfamF.mono_dom hsubQ) hindF hradF hRF hπF
    (fun Φ hΦ hWC => hexpF Φ ⟨hΦ.of_sub hsubQ, hWC⟩) (fun ι Φ hΦ => hentF ι Φ (hΦ.of_sub hsubQ))
    (fun q hq hqn hne ι hι Φ hΦ c hc c' hc' Z =>
      (hiiF q hq hqn 0 le_rfl).2.2.2.2.1 hne ι hι Φ (hΦ.of_sub hsubQ) c hc c' hc' Z)
    _ (fun q r Φ h => hsubX q r Φ h) (fun q r Φ h => hsubP q r Φ h) _ bD _ (CI * γ) _ hCIγ0 hδI hDθ hfamD hc2 hγP hrI
  exact
    { famY := ⟨_, _, bY, by positivity, hYf⟩
      famF₀ := ⟨bF, hfamF.mono_dom hsubQ⟩
      radF := hradF
      expF₀ := fun Φ hΦ hWC => hexpF Φ ⟨hΦ.of_sub hsubQ, hWC⟩
      cG'_le := hcG'1
      famF := ⟨bF, hfamF.mono_dom fun q r Φ h => hsubQ q r Φ (hsubX q r Φ h)⟩
      restrF := hRF
      lieF := fun ι Φ => presLie_of_projD hG (hπF ι Φ)
      expF := fun Φ hΦ => hexpF Φ ⟨hΦ.1.of_sub fun q r Φ h => hsubQ q r Φ (hsubX q r Φ h), hΦ.2.1⟩
      famD := ⟨bD, hfamD⟩
      restrD := hRD
      lieD := hLD
      expD := fun Φ hΦ σ hσ => (hexpD Φ hΦ σ hσ).1
      famK := ⟨bK, hfamK2⟩
      contK := hcontK2
      lieK := hLK2 hLK
      expK := fun x hx Φ hΦ σ hσ => hInvK2 x hx Φ hΦ σ hσ
      pos := fun Y hY J J' hJ hJ' hIq Φ hΦ => by
        obtain ⟨h1, h2, h3⟩ := hposP Y hY J J' hJ hJ' hIq Φ hΦ
        exact ⟨h1, h2, h3⟩ }

end WalkFamilies
end CoreLean

end
