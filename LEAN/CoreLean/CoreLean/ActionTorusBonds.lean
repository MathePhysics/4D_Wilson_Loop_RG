module

public import CoreLean.ActionTorus
public import CoreLean.PolarisationKernel

@[expose] public section

/-! # The bonds of the layer of the zone in the coordinates of `MomentumTorus`

For the minimal sequence of `𝕋` of the order `j`, the bonds of the layer are the bonds `⟨y, y + a_je_μ⟩`,
`y ∈ T^{(j)}`; with `y` in the coordinates of the torus `T^{(k)}` of `MomentumTorus` (side `K = 2L^{m_𝕋 + k − j}`) its
initial fine site is `tr(emb y)` (`zfine`, `initialFine_bondT`). The map `(y, μ) ↦ ⟨y, y + a_je_μ⟩` is a bijection
onto the bonds of the layer (`bondT_bijective`), and the constraint at the bond is `a_j` times the average `Q_k` of
`MomentumTorus` of the scalar field (`Lseq_bondT`).
* `zfine`, `zfine_injective`, `bondT`, `initialFine_bondT`, `bondT_injective`, `bondT_bijective`, `Lseq_bondT`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths SFBounds BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- The fine site `tr(emb y)` of the point `y` of `T^{(j)}`. -/
def zfine (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) :=
  tr (S := zoneT S Q univ j hj) j (MomentumTorus.emb (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j) y)

lemma zfine_inLat (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) : Blocks.InLat S.L j (zfine S Q hj y) :=
  inLat_tr_emb (S := zoneT S Q univ j hj) hj y

lemma zfine_mem (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) :
    S.ef (zfine S Q hj y) ∈ S.TL j :=
  (inLat_iff S.Lpos (N0_eq S) _).1 (zfine_inLat S Q hj y)

lemma zfine_injective : Function.Injective (zfine S Q hj) := by
  intro x y he
  funext i
  have h := congrFun he i
  simp only [zfine, tr_emb (S := zoneT S Q univ j hj) hj] at h
  have hn : 0 < (zoneT S Q univ j hj).L ^ j := pow_pos (zoneT S Q univ j hj).Lpos _
  have hlt (a : ZMod (Kj (zoneT S Q univ j hj) j)) :
      (zoneT S Q univ j hj).L ^ j * a.val < SequenceAverages.N0 (zoneT S Q univ j hj) := by
    rw [← L_pow_mul_K (S := zoneT S Q univ j hj) hj]
    exact Nat.mul_lt_mul_of_pos_left a.val_lt hn
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _), Nat.mod_eq_of_lt (hlt _)] at h
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hn h)

/-- The bond `⟨y, y + a_je_μ⟩` of the layer, `y` in the coordinates of `MomentumTorus`. -/
def bondT (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) (μ : Fin 4) : LBond (zoneT S Q univ j hj) :=
  zoneBond S Q hj (crd S j (S.ef (zfine S Q hj y))) μ

lemma initialFine_bondT (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) (μ : Fin 4) :
    initialFine (zoneT S Q univ j hj) (bondT S Q hj y μ) = zfine S Q hj y := by
  show crd S 0 (levelPoint S j (crd S j (S.ef (zfine S Q hj y)))) = _
  rw [levelPoint_crd S hj (zfine_mem S Q hj y)]
  exact crd_zero_emb S _

lemma bondT_injective : Function.Injective (fun p : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) × Fin 4 =>
    bondT S Q hj p.1 p.2) := by
  intro p q e
  have e' : zoneBond S Q hj (crd S j (S.ef (zfine S Q hj p.1))) p.2 =
      zoneBond S Q hj (crd S j (S.ef (zfine S Q hj q.1))) q.2 := e
  have h1 := (zoneBond_bijective S Q hj).1 (a₁ := (crd S j (S.ef (zfine S Q hj p.1)), p.2))
    (a₂ := (crd S j (S.ef (zfine S Q hj q.1)), q.2)) e'
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have h4 := congrArg (levelPoint S j) h2
  rw [levelPoint_crd S hj (zfine_mem S Q hj _), levelPoint_crd S hj (zfine_mem S Q hj _)] at h4
  have h5 := emb_injective S.Lpos (N0_eq S) h4
  exact Prod.ext (zfine_injective S Q hj h5) h3

lemma card_bonds : Fintype.card (LBond (zoneT S Q univ j hj)) =
    Fintype.card (TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) × Fin 4) := by
  rw [← Fintype.card_of_bijective (zoneBond_bijective S Q hj)]
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  congr 2
  unfold nn Kj
  have hL := L_eq S
  have e : S.mT + (S.k - j) = S.mT + S.k - j := by omega
  rw [e, ← hL]
  rfl

lemma bondT_bijective : Function.Bijective (fun p : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) × Fin 4 =>
    bondT S Q hj p.1 p.2) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨bondT_injective S Q hj, (card_bonds S Q hj).symm⟩

/-- **The constraint at the bond `⟨y, y + a_je_μ⟩` on the fields `ξM`** is `a_j` times the average of `MomentumTorus`. -/
lemma Lseq_bondT (ξ : Fin 4 → Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℂ) (M : Mat)
    (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) (μ : Fin 4) :
    RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC (bondT S Q hj y μ)
        (fun ρ x => ξ ρ x • M) =
      ((sp S.L S.k j : ℂ) * MomentumTorus.Qop (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
        (fun ρ z => ξ ρ (tr (S := zoneT S Q univ j hj) j z)) μ y) • M := by
  rw [RemainderLink.Lseq_apply, Qseq_oneC_Qt]
  show (((sp S.L S.k j : ℝ)) : ℂ) • Qt (zoneT S Q univ j hj) (fun ρ x => ξ ρ x • M) j
    (initialFine (zoneT S Q univ j hj) (bondT S Q hj y μ)) μ = _
  rw [initialFine_bondT, Qt_smul, Qop_tr (zoneT S Q univ j hj) hj, smul_smul]
  rfl

end RetainedSmallField
end CoreLean

end
