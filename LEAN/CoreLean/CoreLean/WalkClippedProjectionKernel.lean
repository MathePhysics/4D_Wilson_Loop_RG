module

public import CoreLean.WalkClippedOperatorUnits
public import CoreLean.WalkVecLocalD

@[expose] public section

/-! The projection derivative on an actual clipped walk cube. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 3200000 in
/-- The derivative of the local scalar projection on a clipped cube has
the small-field kernel bound in the original configuration. -/
theorem clipped_cube_projection_gradient (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
              let P := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
              ∀ (ν : Fin 4) (f : Form0 N (SequenceAverages.N0 T)) (x : Site (SequenceAverages.N0 T)),
                hs (Dfw ((SequenceAverages.a0 T : ℝ) : ℂ) U ν (P f) x) ≤
                  (SequenceAverages.a0 T)⁻¹ *
                    (ScalarHyp.CPg T N (dsf0 T) α *
                      ((T.L : ℝ) ^ T.toDomSeq.sc (bc T.toDomSeq x))⁻¹ *
                      ∑ x', ((T.L : ℝ) ^ (4 * T.toDomSeq.sc (bc T.toDomSeq x')))⁻¹ *
                        Real.exp (-(7 / 32 * thetaB T N (dsf0 T) *
                          T.dF (bc T.toDomSeq x) (bc T.toDomSeq x'))) * hs (f x')) := by
  obtain ⟨m₀, hm₀, a, ha, hGd⟩ := Ps_gradient_sfG G hGc hG (NeZero.pos N) hconn L hL
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα ha' q hq hsmall
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  let Uc : Config N (SequenceAverages.N0 T) := U
  obtain ⟨hW, B, u, huG, hBc, hreg, hU⟩ :=
    clipped_cube_data_of_agree hM hR hme heM hD G hG hwide he hq U V hUV hα₀ hα₁ hα hsmall
  let uT : Site (SequenceAverages.N0 T) → Matˣ := u
  let U' : Config N (SequenceAverages.N0 T) := (cfgX (truncD T D B)).gauge uT
  have hUU (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ nearD T D) :
      Uc μ x = U' μ x := by
    change U μ x = U' μ x
    rw [hU μ x hx]
    have ht : truncD T D B μ x = B μ x := truncD_of_mem hx
    exact congrArg (fun X : Mat => uT x * expU (Complex.I • X) *
      (uT (x + unit (SequenceAverages.N0 T) μ))⁻¹) ht.symm
  have hTl : T.L = L := hSL
  have hTr : 21 * L ≤ T.R := hRe
  have hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h2 : 2 * T.L ≤ T.R := by omega
    exact_mod_cast h2.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hn := hn_of_mM T (hm₀.trans hm)
  have hUD (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : x ∈ D)
      (_ : x + unit _ μ ∈ D) : Uc μ x = U' μ x := hUU μ x (mem_nearD_of_mem hx)
  have hDom (x : Site (SequenceAverages.N0 T)) (hx : T.ef x ∈ T.Ω 1) : x ∈ D :=
    (hW.hwide x hx).1
  have hQ := Qpseq_local' hRM hn hDom hW hUD
  have hproj := PsD_local hG hUU hQ 1
  let P := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D
  have hout (f : Form0 N (SequenceAverages.N0 T)) (x : Site (SequenceAverages.N0 T))
      (hx : x ∉ D) : P f x = 0 := by
    let Qs := QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U'
    let Q := Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U'
    let GpD := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D
    let C := blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D
    let Δ := DeltaP T (fun _ => True) (fun W => LogM (W : Mat)) U' 1
    let E : Module.End ℂ (Form0 N (SequenceAverages.N0 T)) := piF0 hG D
    let z : Form0 N (SequenceAverages.N0 T) := Ring.inverse (ckern E Δ) (Qs (C (Q (GpD f))))
    change E z x = 0
    exact Set.indicator_of_notMem hx (fun y => piProj hG (z y))
  dsimp only
  intro ν f x
  let g : Site (SequenceAverages.N0 T) → Matˣ := fun y => (uT y)⁻¹
  have hf : AdF0 uT (AdF0 g f) = f := by
    funext y
    change Ad (uT y) (Ad (uT y)⁻¹ (f y)) = f y
    have h := Ad_inv_Ad (uT y)⁻¹ (f y)
    rwa [inv_inv] at h
  have key := hGd T hTl hm hTr B α D hW.hwide hreg (by dsimp [α]; positivity) ha' hBc uT huG
    ν (AdF0 g f) x
  rw [hf] at key
  have hd : Dfw ((SequenceAverages.a0 T : ℝ) : ℂ) Uc ν (P f) x =
      Dfw ((SequenceAverages.a0 T : ℝ) : ℂ) U' ν (P f) x :=
    Dfw_frame_eq T hUU _ ν (hout f) x
  change hs (Dfw ((SequenceAverages.a0 T : ℝ) : ℂ) Uc ν
    (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) Uc 1 D f) x) ≤ _
  rw [hproj]
  change hs (Dfw ((SequenceAverages.a0 T : ℝ) : ℂ) Uc ν (P f) x) ≤ _
  rw [hd]
  exact key

end WalkLocal
end CoreLean
