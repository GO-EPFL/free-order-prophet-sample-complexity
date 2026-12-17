import FreeOrder.FullInfo.PriceCover

/-! A certificate for the uppermost range of weights. All checks are
on rational numbers and are reduced by the kernel. -/
open MeasureTheory Set Real Cert Cert.Path Cert.RealBridge
noncomputable section
namespace FreeOrder.FullInfo
namespace Direct

def blocks : List Cell := [
  ⟨0, 0, 53/2000, 0, 0, 0, 51/10000, false⟩,
  ⟨1, 53/2000, 903/10000, 0, 0, 0, 149/10000, false⟩,
  ⟨2, 903/10000, 867/5000, 899/10000, 0, 2061/10000, 129/5000, true⟩,
  ⟨3, 867/5000, 2643/10000, 173/1000, 0, 2647/10000, 383/10000, true⟩,
  ⟨4, 2643/10000, 1777/5000, 1319/5000, 0, 1699/5000, 517/10000, true⟩,
  ⟨5, 1777/5000, 2211/5000, 3549/10000, 0, 4363/10000, 131/2000, true⟩,
  ⟨6, 2211/5000, 2611/5000, 4417/10000, 0, 5603/10000, 197/2500, true⟩,
  ⟨7, 2611/5000, 297/500, 326/625, 0, 3597/5000, 181/2000, true⟩,
  ⟨8, 297/500, 263/400, 1187/2000, 0, 9237/10000, 503/5000, true⟩,
  ⟨9, 263/400, 891/1250, 657/1000, 93/500, 7859/10000, 1081/10000, true⟩,
  ⟨10, 891/1250, 7603/10000, 7123/10000, 183/500, 3061/5000, 281/2500, true⟩,
  ⟨11, 7603/10000, 8009/10000, 7599/10000, 253/500, 1193/2500, 1143/10000, true⟩,
  ⟨12, 8009/10000, 8353/10000, 1601/2000, 123/200, 1861/5000, 1131/10000, true⟩,
  ⟨13, 8353/10000, 4321/5000, 8349/10000, 7/10, 1451/5000, 1091/10000, true⟩,
  ⟨14, 4321/5000, 8883/10000, 4319/5000, 767/1000, 281/1250, 1027/10000, true⟩,
  ⟨15, 8883/10000, 1817/2000, 111/125, 409/500, 1761/10000, 239/2500, true⟩,
  ⟨16, 1817/2000, 2313/2500, 4541/5000, 429/500, 1377/10000, 867/10000, true⟩,
  ⟨17, 2313/2500, 939/1000, 9249/10000, 889/1000, 27/250, 387/5000, true⟩,
  ⟨18, 939/1000, 9503/10000, 9387/10000, 457/500, 833/10000, 339/5000, true⟩,
  ⟨19, 9503/10000, 2399/2500, 9501/10000, 93/100, 177/2500, 59/1000, true⟩,
  ⟨20, 2399/2500, 9673/10000, 4797/5000, 941/1000, 323/5000, 32/625, true⟩,
  ⟨21, 9673/10000, 1947/2000, 9671/10000, 951/1000, 143/2500, 429/10000, true⟩,
  ⟨22, 1947/2000, 4893/5000, 9733/10000, 479/500, 27/500, 91/2500, true⟩,
  ⟨23, 4893/5000, 1, 1223/1250, 241/250, 51/1000, 413/2500, true⟩]

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem blocks_cover : cover blocks 0 = true := by decide +kernel

theorem end_0_0 : endpoint 10 (18/25) blocks (0) (0) := by decide +kernel
theorem end_0_1 : endpoint 10 (18/25) blocks (0) (1/8) := by decide +kernel
theorem end_1_1 : endpoint 10 (18/25) blocks (5997/32000) (1/8) := by decide +kernel
theorem end_1_2 : endpoint 10 (18/25) blocks (5997/32000) (1/4) := by decide +kernel
theorem end_2_2 : endpoint 10 (18/25) blocks (1999/6400) (1/4) := by decide +kernel
theorem end_2_3 : endpoint 10 (18/25) blocks (1999/6400) (3/8) := by decide +kernel
theorem end_3_3 : endpoint 10 (18/25) blocks (13993/32000) (3/8) := by decide +kernel
theorem end_3_4 : endpoint 10 (18/25) blocks (13993/32000) (1/2) := by decide +kernel
theorem end_4_4 : endpoint 10 (18/25) blocks (17991/32000) (1/2) := by decide +kernel
theorem end_4_5 : endpoint 10 (18/25) blocks (17991/32000) (5/8) := by decide +kernel
theorem end_5_5 : endpoint 10 (18/25) blocks (21989/32000) (5/8) := by decide +kernel
theorem end_5_6 : endpoint 10 (18/25) blocks (21989/32000) (3/4) := by decide +kernel
theorem end_6_6 : endpoint 10 (18/25) blocks (25987/32000) (3/4) := by decide +kernel
theorem end_6_7 : endpoint 10 (18/25) blocks (25987/32000) (7/8) := by decide +kernel
theorem end_7_7 : endpoint 10 (18/25) blocks (5997/6400) (7/8) := by decide +kernel
theorem end_7_8 : endpoint 10 (18/25) blocks (5997/6400) (1) := by decide +kernel
end Direct
open Direct
theorem direct_large (p : Profile) {α : ℝ} (ha : Params α) (hw : 720/1000 ≤ p.a) :
    IntegrableOn (p.rate α) (Ioi 0) ∧ p.Load α ≤ 1-p.a/2000 := by
  apply load_of_series p ha 10
  intro x hx
  have hweight : ((18/25 : ℚ):ℝ) ≤ p.a := by push_cast; linarith only [hw]
  have h₀ : ((0:ℚ):ℝ) ≤ x := by simpa using hx.1
  have h₁ : x ≤ ((1:ℚ):ℝ) := by simpa using hx.2.trans p.μu.le
  rcases le_total x (((1/8):ℚ):ℝ) with hu|h₀
  · exact price p ha hweight hx blocks_cover h₀ hu (by norm_num) (by norm_num) end_0_0 end_0_1
  rcases le_total x (((1/4):ℚ):ℝ) with hu|h₀
  · exact price p ha hweight hx blocks_cover h₀ hu (by norm_num) (by norm_num) end_1_1 end_1_2
  rcases le_total x (((3/8):ℚ):ℝ) with hu|h₀
  · exact price p ha hweight hx blocks_cover h₀ hu (by norm_num) (by norm_num) end_2_2 end_2_3
  rcases le_total x (((1/2):ℚ):ℝ) with hu|h₀
  · exact price p ha hweight hx blocks_cover h₀ hu (by norm_num) (by norm_num) end_3_3 end_3_4
  rcases le_total x (((5/8):ℚ):ℝ) with hu|h₀
  · exact price p ha hweight hx blocks_cover h₀ hu (by norm_num) (by norm_num) end_4_4 end_4_5
  rcases le_total x (((3/4):ℚ):ℝ) with hu|h₀
  · exact price p ha hweight hx blocks_cover h₀ hu (by norm_num) (by norm_num) end_5_5 end_5_6
  rcases le_total x (((7/8):ℚ):ℝ) with hu|h₀
  · exact price p ha hweight hx blocks_cover h₀ hu (by norm_num) (by norm_num) end_6_6 end_6_7
  exact price p ha hweight hx blocks_cover h₀ h₁ (by norm_num) (by norm_num) end_7_7 end_7_8
end FreeOrder.FullInfo
end
