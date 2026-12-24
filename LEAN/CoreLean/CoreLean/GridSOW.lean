module

public import CoreLean.SOWFamilies
public import CoreLean.GridMW1
public import CoreLean.GridMW2

@[expose] public section

/-! # The families of `lem:second-operator-walks` under grid maps

The families of `lem:second-operator-walks` (`SOWConclusion` at the families of `SOWFamilies`) are built from the
family of `G` at the reset quadruple, the family `Δ^{(2)}`, the families of `Q h²`, `Q^* h̄²`, of `𝔰 ↦ f_𝔰`
(`dwTW`), and of `(Y + 𝒵)^{-1}`, by chains (`tωC`), products, unions, negation, and the constructions of
`cor:landau-block-inverse` and `lem:perturbed-block-inverse`. Each is transported from its constituents, on `𝔔_X`,
at quadruples at which the local series of `(Y + 𝒵)^{-1}` converge in both settings (`BIWConv`), with the data of
`(𝒯_κ)` vanishing off the bonds with their initial site in `□̃_0⁰` of the first cube.
* `FamTransport.neg`, `WGrid.BIWConv`, `WGrid.famTransport_tG`, `_tΔ`, `_tC`, `_tA`, `_tB`, `_tD`, `_tE`, `_tZ`, `_tI`,
  `_tT3`, `_tGt`, `_tF3`, `_tF`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ}

section Neg

variable {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} {ΩD : Set (Tor (ellT T.L T.mT))}
  {ΩD' : Set (Tor (ellT T'.L T'.mT))} {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}
  {τ : GridMap T T' n X} {hk : T'.k = T.k} {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂']
  [NormedSpace ℂ E₂'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'}

/-- **The negatives of a transported family are transported**, for a transport of the values commuting with `-1`. -/
theorem FamTransport.neg {RW : ℕ} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {I I' : Type*}
    {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk hD' RW}
    {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'} (hT₂ : ∀ g, T₂ (-g) = -T₂ g)
    (h : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω K ω' K') :
    FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω (fun ι Φ => -(K ι Φ)) ω' (fun ι Φ => -(K' ι Φ)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun Φ Φ' hΦ hE f => ?_⟩⟩
  simp only [ContinuousLinearMap.neg_apply]
  rw [(he ι).2 Φ Φ' hΦ hE f, hT₂]

end Neg

namespace WGrid

variable (G : WGrid) [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {RW : ℕ} (hRW : 2 ≤ RW) {RX : ℕ}
  (hRXW : RX ≤ RW) (γb : ℝ) {ccube cE γ β : ℝ}

/-- **The convergence of the local series of `(Y + 𝒵)^{-1}` in both settings**: at the quadruples admissible on
`□̃^{32L}` of a good cube for `𝔔_Y`, and at the quadruples of the second setting related to their transports. -/
def BIWConv (RX : ℕ) (ccube cE : ℝ) : Prop :=
  (∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
    WalkFamilies.Admissible G.hD RW (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX) (enl q (32 * G.T.L)) Φ →
    Summable fun ι : Isq G.hD RW (tωYB G.hD hRW) q => Aterm G.hD hG γb (tKYB G.hme G.heM G.hD GG hG hRW) ι.1 Φ) ∧
  ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
    WalkFamilies.Admissible G.hD RW (QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX) (enl q (32 * G.T.L)) Φ →
    G.τ.QuadCorr (enl q (32 * G.T.L)) Φ Φ' →
    Summable fun ι' : Isq G.hD' RW (tωYB G.hD' hRW) (G.cm q) =>
      Aterm G.hD' hG γb (tKYB G.hme G.heM' G.hD' GG hG hRW) ι'.1 Φ'

local notation "QX" => QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ β

lemma transportF1_neg (g : Form1 N (SequenceAverages.N0 G.T)) :
    G.τ.transportF1 G.X (-g) = -G.τ.transportF1 G.X g :=
  funext fun _ => map_neg _ _

/-- **The family of `G` at the reset quadruple** on `𝔔_X`. -/
theorem famTransport_tG (hγ : 0 < γ) (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QX (fun w => w.X)
      (fun w => w.X) (tωG G.hD hRW) (tKG G.hme G.heM G.hD GG hG) (tωG G.hD' hRW) (tKG G.hme G.heM' G.hD' GG hG) :=
  G.famTransport_reset ((G.famTransport_gws hG hρd QX two_le_two_nat).lift hRW)
    (fun _ _ h => admissible_reset (QXT_reset ccube cE RX γ β hγ) h)

/-- **The family `Δ^{(2)}`** on `𝔔_X`, from `(𝒯_κ)` with its data on the bonds near the first cube. -/
theorem famTransport_tΔ (hγ : 0 < γ) (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
    (hS : G.BIWConv hG hRW γb RX ccube cE)
    (hsupp : ∀ t Φ s (c : LBond G.T), WalkFamilies.cm c ∉ enl (tωTm G.hD hRW hRXW t).first.1 0 →
      tKTm G.hme G.heM G.hD GG hG hRW hRXW γb t Φ s c = 0) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QX (fun w => w.X)
      (fun w => w.X) (tωΔ G.hD hRW hRXW) (tKΔ G.hme G.heM G.hD GG hG hRW hRXW γb) (tωΔ G.hD' hRW hRXW)
      (tKΔ G.hme G.heM' G.hD' GG hG hRW hRXW γb) :=
  G.famTransport_delta hsm (G.famTransport_mwT hG hRW hRXW γb hγ hρd hsm hsm' hRX hS.1 hS.2) hsupp

variable (hγ : 0 < γ) (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
  (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
  (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
  (hS : G.BIWConv hG hRW γb RX ccube cE)
  (hsupp : ∀ t Φ s (c : LBond G.T), WalkFamilies.cm c ∉ enl (tωTm G.hD hRW hRXW t).first.1 0 →
    tKTm G.hme G.heM G.hD GG hG hRW hRXW γb t Φ s c = 0)

include hγ hρd hsm hsm' hRX hS hsupp

/-- **The chains of `GΔ^{(2)}`** on `𝔔_X`. -/
theorem famTransport_tC :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QX (fun w => w.X)
      (fun w => w.X) (tωC G.hD hRW hRXW) (tKC G.hme G.heM G.hD GG hG hRW hRXW γb) (tωC G.hD' hRW hRXW)
      (tKC G.hme G.heM' G.hD' GG hG hRW hRXW γb) := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  exact FamTransport.chains (G.famTransport_prodW (G.famTransport_tG hG hRW hγ hρd)
    (G.famTransport_tΔ hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)) (serW _) (fun _ => rfl) (serW _)
    (fun _ => rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl

/-- **`G_c - G`** (`lem:second-operator-walks`(i)) on `𝔔_X`. -/
theorem famTransport_tA :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QX (fun w => w.X)
      (fun w => w.X) (tωA G.hD hRW hRXW) (tKA G.hme G.heM G.hD GG hG hRW hRXW γb) (tωA G.hD' hRW hRXW)
      (tKA G.hme G.heM' G.hD' GG hG hRW hRXW γb) :=
  G.famTransport_prodW (G.famTransport_tC hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)
    (G.famTransport_tG hG hRW hγ hρd)

/-- **`G_c`** on `𝔔_X`. -/
theorem famTransport_tB :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QX (fun w => w.X)
      (fun w => w.X) (tωB G.hD hRW hRXW) (tKB G.hme G.heM G.hD GG hG hRW hRXW γb) (tωB G.hD' hRW hRXW)
      (tKB G.hme G.heM' G.hD' GG hG hRW hRXW γb) :=
  (G.famTransport_tG hG hRW hγ hρd).sumElim (G.famTransport_tA hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)

/-- **`(G_c - G)f`** (`lem:second-operator-walks`(iv)) on `𝔔_X`. -/
theorem famTransport_tD :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) (G.τ.transportF1 (N := N) G.X) QX (fun w => w.X)
      (fun w => w.X) (tωD G.hD hRW hRXW) (tKD G.hme G.heM G.hD GG hG hRW hRXW γb) (tωD G.hD' hRW hRXW)
      (tKD G.hme G.heM' G.hD' GG hG hRW hRXW γb) :=
  G.famTransport_prodW (G.famTransport_tC hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)
    (G.famTransport_dw hG hρd QX hRW)

/-- **`G_c f`** on `𝔔_X`. -/
theorem famTransport_tE :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) (G.τ.transportF1 (N := N) G.X) QX (fun w => w.X)
      (fun w => w.X) (tωE G.hD hRW hRXW) (tKE G.hme G.heM G.hD GG hG hRW hRXW γb) (tωE G.hD' hRW hRXW)
      (tKE G.hme G.heM' G.hD' GG hG hRW hRXW γb) :=
  (G.famTransport_dw hG hρd QX hRW).sumElim (G.famTransport_tD hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)

/-- **`𝒵_c = Q(G_c - G)Q^*`** (`lem:second-operator-walks`(ii)) on `𝔔_X`. -/
theorem famTransport_tZ :
    FamTransport G.τ G.hk G.transportD G.transportD QX (fun w => w.X)
      (fun w => w.X) (tωZ G.hD hRW hRXW) (tKZ G.hme G.heM G.hD GG hG hRW hRXW γb) (tωZ G.hD' hRW hRXW)
      (tKZ G.hme G.heM' G.hD' GG hG hRW hRXW γb) :=
  G.famTransport_trip3 (G.famTransport_luQ _ RW) (G.famTransport_tA hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)
    (G.famTransport_luQs _ RW)

/-- **`(Y + 𝒵 + 𝒵_c)^{-1}`** (`lem:second-operator-walks`(ii)) on `𝔔_X`. -/
theorem famTransport_tI :
    FamTransport G.τ G.hk G.transportD G.transportD QX (fun w => w.X)
      (fun w => w.X) (tωI G.hD hRW hRXW) (tKI G.hme G.heM G.hD GG hG hRW hRXW γb) (tωI G.hD' hRW hRXW)
      (tKI G.hme G.heM' G.hD' GG hG hRW hRXW γb) := by
  have hY := (G.famTransport_mwY hG hRW hRXW γb hρd (QY_reset ccube cE RX) hsm hsm' hRX hS.1 hS.2).mono_dom
    (𝔔₀ := QX) fun q r _ h => h.1
  exact G.famTransport_pb hY (G.famTransport_tZ hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)

/-- **`Q^*h̄²(Y + 𝒵 + 𝒵_c)^{-1}Qh²·G_c f`** on `𝔔_X`. -/
theorem famTransport_tT3 :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) (G.τ.transportF1 (N := N) G.X) QX (fun w => w.X)
      (fun w => w.X) (tωT3 G.hD hRW hRXW) (tKT3 G.hme G.heM G.hD GG hG hRW hRXW γb) (tωT3 G.hD' hRW hRXW)
      (tKT3 G.hme G.heM' G.hD' GG hG hRW hRXW γb) :=
  G.famTransport_prodW (G.famTransport_luQs _ RW)
    (G.famTransport_prodW (G.famTransport_tI hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)
      (G.famTransport_prodW (G.famTransport_luQ _ RW)
        (G.famTransport_tE hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)))

/-- **`G̃f`** (`lem:second-operator-walks`(iv), the last family) on `𝔔_X`. -/
theorem famTransport_tGt :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) (G.τ.transportF1 (N := N) G.X) QX (fun w => w.X)
      (fun w => w.X) (tωGt G.hD hRW hRXW) (tKGt G.hme G.heM G.hD GG hG hRW hRXW γb) (tωGt G.hD' hRW hRXW)
      (tKGt G.hme G.heM' G.hD' GG hG hRW hRXW γb) :=
  (G.famTransport_tE hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp).sumElim
    ((G.famTransport_prodW (G.famTransport_tB hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)
      (G.famTransport_tT3 hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)).neg G.transportF1_neg)

/-- **`Q^*h̄²(Y + 𝒵 + 𝒵_c)^{-1}Qh²·G_c`** (the right factor of `lem:second-operator-walks`(iii)) on `𝔔_X`. -/
theorem famTransport_tF3 :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QX (fun w => w.X)
      (fun w => w.X) (prodW (walkZ G.hD RW) (prodW (tωI G.hD hRW hRXW) (prodW (walkZ G.hD RW) (tωB G.hD hRW hRXW))))
      (prodK (ω := walkZ G.hD RW) (ω' := prodW (tωI G.hD hRW hRXW) (prodW (walkZ G.hD RW) (tωB G.hD hRW hRXW)))
        (tKQs G.hD) (prodK (ω := tωI G.hD hRW hRXW) (ω' := prodW (walkZ G.hD RW) (tωB G.hD hRW hRXW))
          (tKI G.hme G.heM G.hD GG hG hRW hRXW γb)
          (prodK (ω := walkZ G.hD RW) (ω' := tωB G.hD hRW hRXW) (tKQ G.hD) (tKB G.hme G.heM G.hD GG hG hRW hRXW γb))))
      (prodW (walkZ G.hD' RW) (prodW (tωI G.hD' hRW hRXW) (prodW (walkZ G.hD' RW) (tωB G.hD' hRW hRXW))))
      (prodK (ω := walkZ G.hD' RW) (ω' := prodW (tωI G.hD' hRW hRXW) (prodW (walkZ G.hD' RW) (tωB G.hD' hRW hRXW)))
        (tKQs G.hD') (prodK (ω := tωI G.hD' hRW hRXW) (ω' := prodW (walkZ G.hD' RW) (tωB G.hD' hRW hRXW))
          (tKI G.hme G.heM' G.hD' GG hG hRW hRXW γb)
          (prodK (ω := walkZ G.hD' RW) (ω' := tωB G.hD' hRW hRXW) (tKQ G.hD')
            (tKB G.hme G.heM' G.hD' GG hG hRW hRXW γb)))) :=
  G.famTransport_prodW (G.famTransport_luQs _ RW)
    (G.famTransport_prodW (G.famTransport_tI hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)
      (G.famTransport_prodW (G.famTransport_luQ _ RW)
        (G.famTransport_tB hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)))

/-- **`G̃`** (`lem:second-operator-walks`(iii)): `G_c - G_c·Q^*h̄²(Y + 𝒵 + 𝒵_c)^{-1}Qh²·G_c` on `𝔔_X`. -/
theorem famTransport_tF :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QX (fun w => w.X)
      (fun w => w.X)
      (Sum.elim (tωB G.hD hRW hRXW) (prodW (tωB G.hD hRW hRXW)
        (prodW (walkZ G.hD RW) (prodW (tωI G.hD hRW hRXW) (prodW (walkZ G.hD RW) (tωB G.hD hRW hRXW))))))
      (Sum.elim (tKB G.hme G.heM G.hD GG hG hRW hRXW γb) (fun q Φ => -(prodK (ω := tωB G.hD hRW hRXW)
        (ω' := prodW (walkZ G.hD RW) (prodW (tωI G.hD hRW hRXW) (prodW (walkZ G.hD RW) (tωB G.hD hRW hRXW))))
        (tKB G.hme G.heM G.hD GG hG hRW hRXW γb)
        (prodK (ω := walkZ G.hD RW) (ω' := prodW (tωI G.hD hRW hRXW) (prodW (walkZ G.hD RW) (tωB G.hD hRW hRXW)))
          (tKQs G.hD) (prodK (ω := tωI G.hD hRW hRXW) (ω' := prodW (walkZ G.hD RW) (tωB G.hD hRW hRXW))
            (tKI G.hme G.heM G.hD GG hG hRW hRXW γb)
            (prodK (ω := walkZ G.hD RW) (ω' := tωB G.hD hRW hRXW) (tKQ G.hD)
              (tKB G.hme G.heM G.hD GG hG hRW hRXW γb)))) q Φ)))
      (Sum.elim (tωB G.hD' hRW hRXW) (prodW (tωB G.hD' hRW hRXW)
        (prodW (walkZ G.hD' RW) (prodW (tωI G.hD' hRW hRXW) (prodW (walkZ G.hD' RW) (tωB G.hD' hRW hRXW))))))
      (Sum.elim (tKB G.hme G.heM' G.hD' GG hG hRW hRXW γb) (fun q Φ => -(prodK (ω := tωB G.hD' hRW hRXW)
        (ω' := prodW (walkZ G.hD' RW) (prodW (tωI G.hD' hRW hRXW) (prodW (walkZ G.hD' RW) (tωB G.hD' hRW hRXW))))
        (tKB G.hme G.heM' G.hD' GG hG hRW hRXW γb)
        (prodK (ω := walkZ G.hD' RW) (ω' := prodW (tωI G.hD' hRW hRXW) (prodW (walkZ G.hD' RW) (tωB G.hD' hRW hRXW)))
          (tKQs G.hD') (prodK (ω := tωI G.hD' hRW hRXW) (ω' := prodW (walkZ G.hD' RW) (tωB G.hD' hRW hRXW))
            (tKI G.hme G.heM' G.hD' GG hG hRW hRXW γb)
            (prodK (ω := walkZ G.hD' RW) (ω' := tωB G.hD' hRW hRXW) (tKQ G.hD')
              (tKB G.hme G.heM' G.hD' GG hG hRW hRXW γb)))) q Φ))) :=
  (G.famTransport_tB hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp).sumElim
    ((G.famTransport_prodW (G.famTransport_tB hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)
      (G.famTransport_tF3 hG hRW hRXW γb hγ hρd hsm hsm' hRX hS hsupp)).neg G.transportF1_neg)

end WGrid

end GridMaps
end CoreLean
