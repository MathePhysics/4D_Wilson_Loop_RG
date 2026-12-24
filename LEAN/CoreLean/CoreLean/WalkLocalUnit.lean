/-
The invertibility of the compressed local block kernel at the walk configuration (BALABAN_CORE.tex, the proof of the
statements of `thm:walks` on the block inverse: "`ν ≔ C_□h_□μ` is defined"): near the Dirichlet domain of the cube
the configuration `𝐔` is a gauge transform `V^u` of the configuration of the truncated field (`hbond`); the operators
of the local sequence only see the links there (`Qpseq_local'`, `Mop_local`), and at `V^u` the kernel is invertible
(`ops_exist_sfG`, the domain `Ω_D` of the cube being wide, `cubeDir_wide`).

* `regOn_of_reg`, `local_ckern_unit`.
-/
module

public import CoreLean.TacticBase
public import CoreLean.WalkLocalC
public import CoreLean.SFGaugeOps

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox SFBox.SeqDomBox WalkBridge
  PartitionUnity CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A regular field is regular near every domain. -/
lemma regOn_of_reg {T : SeqDom} {ΩD : Set (Site (SequenceAverages.N0 T))}
    {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ} (H : RegField T X α₁) : RegFieldOn T ΩD X α₁ :=
  ⟨fun i x μ _ h1 h2 => H.hA i x μ h1 h2, fun i x μ ν _ _ h1 h2 => H.hdA i x μ ν h1 h2⟩

/-- A field whose truncation to a domain is regular is regular near the domain, where the two coincide. -/
lemma regOn_of_reg_truncD {T : SeqDom} {ΩD : Set (Site (SequenceAverages.N0 T))}
    {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ} (H : RegField T (truncD T ΩD X) α₁) :
    RegFieldOn T ΩD X α₁ :=
  ⟨fun i x μ hx h1 h2 => by
    have h := H.hA i x μ h1 h2
    rwa [truncD_of_mem hx] at h,
   fun i x μ ν hx hx' h1 h2 => by
    have h := H.hdA i x μ ν h1 h2
    rwa [truncD_of_mem hx, truncD_of_mem hx'] at h⟩

/-- **The compressed local block kernel is invertible at the walk configuration.** -/
theorem local_ckern_unit [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q),
        S.L = L → m0 ≤ (cubeT hM hR hq hme heM).mM → 21 * L ≤ (cubeT hM hR hq hme heM).R →
        MCond (cubeT hM hR hq hme heM) N → 2 ≤ e →
        ∀ (U : Config N (SequenceAverages.N0 S)) (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
          (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.carrier) → (∀ μ x, B μ x ∈ G.lieC) →
        ∀ {α₁ : ℝ}, RegField (cubeT hM hR hq hme heM)
            (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁ → 0 ≤ α₁ → α₁ ≤ a →
        (∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
          U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z) →
        IsUnit (ckern (piB (cubeT hM hR hq hme heM) hG (cubeD (S := S) hM hR hq hme heM))
          (Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
            (cubeD (S := S) hM hR hq hme heM))
            (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
            (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U))) := by
  obtain ⟨m0, hm0, a, ha, hops⟩ := ops_exist_sfG G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM q hq hSL hm hRT hMC he U B u huG hBc α₁ hX hα0 hαa hbond
  have hW := cubeDir_wide hM hR hme heM (r := 0) hq he
  have hD : ∀ x, (cubeT hM hR hq hme heM).ef x ∈ (cubeT hM hR hq hme heM).Ω 1 →
      x ∈ cubeD (S := S) hM hR hq hme heM := fun x hx => (hW.hwide x hx).1
  have hUD : ∀ μ x, x ∈ cubeD (S := S) hM hR hq hme heM → x + unit _ μ ∈ cubeD (S := S) hM hR hq hme heM →
      U μ x = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ x :=
    fun μ x hx _ => hbond μ x (mem_nearD_of_mem hx)
  have hQp := Qpseq_local' (S := (cubeT hM hR hq hme heM)) hMC.hRM2' hMC.hn hD hW hUD
  rw [Mop_local (S := (cubeT hM hR hq hme heM)) hG hbond hQp 1]
  exact (hops (cubeT hM hR hq hme heM) hSL hm hRT B α₁ (cubeD (S := S) hM hR hq hme heM) hW.hwide
    (regOn_of_reg_truncD hX) hα0 hαa hBc u huG).2.1

end WalkLocal
end CoreLean

end
