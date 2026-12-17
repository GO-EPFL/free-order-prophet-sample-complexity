import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q79xRead1 : Source := (((Grid.page0.discount.pull 4 0xc0602a060).append 4 (Grid.page512.discount.pull 4 0x8010081c0)).append 8 (Grid.page1024.discount.slice 128 1))
private theorem q79xRead1Ok : q79xRead1.Valid 9 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0xc0602a060).append (Grid.verified512.1.pullFull 4 0x8010081c0)).append (Grid.verified1024.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q79xRead2 : Source := (((Grid.page0.discount.pull 4 0xf07830078).append 4 (Grid.page1024.discount.slice 128 1)).append 5 ((Grid.page512.discount.pull 3 0x70140a0).append 3 (Grid.page1024.discount.slice 320 1)))
private theorem q79xRead2Ok : q79xRead2.Valid 9 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0xf07830078).append (Grid.verified1024.1.slice (i:=128) (m:=1) (by decide +kernel))).append ((Grid.verified512.1.pullFull 3 0x70140a0).append (Grid.verified1024.1.slice (i:=320) (m:=1) (by decide +kernel))))
private def q79xRead3 : Source := (Grid.page0.discount.pull 9 0x0)
private theorem q79xRead3Ok : q79xRead3.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x0)
private def q79xRead4 : Source := (Grid.page0.discount.pull 9 0x1008040201008040201)
private theorem q79xRead4Ok : q79xRead4.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x1008040201008040201)
private def q79xRead5 : Source := (((Grid.page0.discount.pull 4 0x6e3715e00).append 4 (Grid.page512.discount.slice 233 1)).append 5 ((Grid.page0.discount.pull 2 0x3198c).append 2 (Grid.page512.discount.pull 2 0x32a3c)))
private theorem q79xRead5Ok : q79xRead5.Valid 9 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0x6e3715e00).append (Grid.verified512.1.slice (i:=233) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.pullFull 2 0x3198c).append (Grid.verified512.1.pullFull 2 0x32a3c)))
private def q79xRead6 : Source := (((Grid.page0.discount.pull 4 0x6eb756001).append 4 (Grid.page512.discount.slice 234 1)).append 5 ((Grid.page0.discount.pull 2 0x31b8d).append 2 (Grid.page512.discount.pull 2 0x32c3d)))
private theorem q79xRead6Ok : q79xRead6.Valid 9 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0x6eb756001).append (Grid.verified512.1.slice (i:=234) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.pullFull 2 0x31b8d).append (Grid.verified512.1.pullFull 2 0x32c3d)))
private def q79xRead7 : Source := ((Grid.page0.discount.append 512 Grid.page512.discount).append 1024 Grid.page1024.discount)
private theorem q79xRead7Ok : q79xRead7.Valid 1536 Sample.v := ((Grid.verified0.1.append Grid.verified512.1).append Grid.verified1024.1)
private def q79xRead8 : Source := (q79xRead7.block 9 0x43902b901f9020203790142014b01120022)
private theorem q79xRead8Ok : q79xRead8.Valid 9 Sample.v := (q79xRead7Ok.block (m:=9) (code:=0x43902b901f9020203790142014b01120022) (by decide +kernel))
private def q79xRead9 : Source := (((Grid.page0.discount.pull 4 0xdaef2aa4d).append 4 (Grid.page1024.discount.slice 78 1)).append 5 ((Grid.page512.discount.pull 3 0x638dc75).append 3 (Grid.page1024.discount.slice 270 1)))
private theorem q79xRead9Ok : q79xRead9.Valid 9 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0xdaef2aa4d).append (Grid.verified1024.1.slice (i:=78) (m:=1) (by decide +kernel))).append ((Grid.verified512.1.pullFull 3 0x638dc75).append (Grid.verified1024.1.slice (i:=270) (m:=1) (by decide +kernel))))
private def q79xRead10 : Source := (Grid.aux0.phi.pull 9 0x31188c454311508c542a)
private theorem q79xRead10Ok : q79xRead10.Valid 9 Sample.phi :=
  (Grid.certified0.phi.short 9 0x31188c454311508c542a (by decide +kernel))
private def q79xRead11 : Source := (Grid.aux0.dphi.pull 9 0x31188c454311508c542a)
private theorem q79xRead11Ok : q79xRead11.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x31188c454311508c542a (by decide +kernel))
private def q79xRead12 : Source := (Grid.aux0.dphi.pull 9 0x32190c8563215890562b)
private theorem q79xRead12Ok : q79xRead12.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x32190c8563215890562b (by decide +kernel))
private def q79xRead13 : Source := (Grid.aux0.phi.pull 9 0x46231187a461e8d07a3d)
private theorem q79xRead13Ok : q79xRead13.Valid 9 Sample.phi :=
  (Grid.certified0.phi.short 9 0x46231187a461e8d07a3d (by decide +kernel))
private def q79xRead14 : Source := (Grid.aux0.dphi.pull 9 0x46231187a461e8d07a3d)
private theorem q79xRead14Ok : q79xRead14.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x46231187a461e8d07a3d (by decide +kernel))
private def q79xRead15 : Source := (Grid.aux0.dphi.pull 9 0x472391c7c471f0d47c3e)
private theorem q79xRead15Ok : q79xRead15.Valid 9 Sample.dphi :=
  (Grid.certified0.dphi.short 9 0x472391c7c471f0d47c3e (by decide +kernel))
private def q79xRead16 : Source := (Grid.aux0.sinc.pull 9 0x31188c454311508c542a)
private theorem q79xRead16Ok : q79xRead16.Valid 9 Sample.sinc :=
  (Grid.certified0.sinc.short 9 0x31188c454311508c542a (by decide +kernel))
private def q79xRead17 : Source := (Grid.aux0.sinc.pull 9 0x472391c7c471f0d47c3e)
private theorem q79xRead17Ok : q79xRead17.Valid 9 Sample.sinc :=
  (Grid.certified0.sinc.short 9 0x472391c7c471f0d47c3e (by decide +kernel))
private def q79xRead18 : Source := (Grid.aux0.th.pull 9 0x31188c454311508c542a)
private theorem q79xRead18Ok : q79xRead18.Valid 9 Sample.th :=
  (Grid.certified0.th.short 9 0x31188c454311508c542a (by decide +kernel))
private def q79xRead19 : Source := (Grid.aux0.th.pull 9 0x472391c7c471f0d47c3e)
private theorem q79xRead19Ok : q79xRead19.Valid 9 Sample.th :=
  (Grid.certified0.th.short 9 0x472391c7c471f0d47c3e (by decide +kernel))
private def q79xRead20 : Source := (((Grid.page0.discount.pull 4 0xd86c2d06c).append 4 (Grid.page1024.discount.slice 32 1)).append 5 ((Grid.page512.discount.pull 3 0x580e070).append 3 (Grid.page1024.discount.slice 224 1)))
private theorem q79xRead20Ok : q79xRead20.Valid 9 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0xd86c2d06c).append (Grid.verified1024.1.slice (i:=32) (m:=1) (by decide +kernel))).append ((Grid.verified512.1.pullFull 3 0x580e070).append (Grid.verified1024.1.slice (i:=224) (m:=1) (by decide +kernel))))
private def q79xRead21 : Source := (((Grid.page0.price.pull 4 0xc0602a060).append 4 (Grid.page512.price.pull 4 0x8010081c0)).append 8 (Grid.page1024.price.slice 128 1))
private theorem q79xRead21Ok : q79xRead21.Valid 9 Sample.U :=
  (((Grid.verified0.2.pullFull 4 0xc0602a060).append (Grid.verified512.2.pullFull 4 0x8010081c0)).append (Grid.verified1024.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q79xRead22 : Source := (((Grid.page0.price.pull 4 0xf0f870279).append 4 (Grid.page1024.price.slice 129 1)).append 5 ((Grid.page512.price.pull 3 0x70542a1).append 3 (Grid.page1024.price.slice 321 1)))
private theorem q79xRead22Ok : q79xRead22.Valid 9 Sample.U :=
  (((Grid.verified0.2.pullFull 4 0xf0f870279).append (Grid.verified1024.2.slice (i:=129) (m:=1) (by decide +kernel))).append ((Grid.verified512.2.pullFull 3 0x70542a1).append (Grid.verified1024.2.slice (i:=321) (m:=1) (by decide +kernel))))
private def q79xRead23 : Source := (((Grid.page0.price.pull 4 0xd86c2d06c).append 4 (Grid.page1024.price.slice 32 1)).append 5 ((Grid.page512.price.pull 3 0x580e070).append 3 (Grid.page1024.price.slice 224 1)))
private theorem q79xRead23Ok : q79xRead23.Valid 9 Sample.U :=
  (((Grid.verified0.2.pullFull 4 0xd86c2d06c).append (Grid.verified1024.2.slice (i:=32) (m:=1) (by decide +kernel))).append ((Grid.verified512.2.pullFull 3 0x580e070).append (Grid.verified1024.2.slice (i:=224) (m:=1) (by decide +kernel))))
private def q79xRead24 : Source := (((Grid.page0.price.pull 4 0xd8ec6d26d).append 4 (Grid.page1024.price.slice 33 1)).append 5 ((Grid.page512.price.pull 3 0x584e271).append 3 (Grid.page1024.price.slice 225 1)))
private theorem q79xRead24Ok : q79xRead24.Valid 9 Sample.U :=
  (((Grid.verified0.2.pullFull 4 0xd8ec6d26d).append (Grid.verified1024.2.slice (i:=33) (m:=1) (by decide +kernel))).append ((Grid.verified512.2.pullFull 3 0x584e271).append (Grid.verified1024.2.slice (i:=225) (m:=1) (by decide +kernel))))
private def q79xRead25 : Source := (Grid.page0.discount.pull 9 0xe0501c0c0c020100601)
private theorem q79xRead25Ok : q79xRead25.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0xe0501c0c0c020100601)
private def q79xRead26 : Source := (Grid.page0.discount.pull 9 0x9030100608010080200)
private theorem q79xRead26Ok : q79xRead26.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x9030100608010080200)
private def q79xRead27 : Source := (Grid.page0.discount.pull 9 0x31188c454311508c542a)
private theorem q79xRead27Ok : q79xRead27.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x31188c454311508c542a)
private def q79xRead28 : Source := (Grid.page0.discount.pull 9 0x46231187a461e8d07a3d)
private theorem q79xRead28Ok : q79xRead28.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x46231187a461e8d07a3d)
private def q79xRead29 : Source := (Grid.page0.discount.pull 9 0x3a1c0d45a3916094562a)
private theorem q79xRead29Ok : q79xRead29.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x3a1c0d45a3916094562a)
private def q79xRead30 : Source := (Grid.page0.discount.pull 9 0x55289388853210e4823e)
private theorem q79xRead30Ok : q79xRead30.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0x55289388853210e4823e)
def q79xInput : Cubes := ⟨⟨⟨packedWord(9,39,288230401921515520,0x420000000054000000007800000000f000000003600000000240000000048000000007800000000000000000),true⟩,⟨packedWord(9,39,288230408363966464,0x4c8000000069000000008a0000000114000000040800000002d000000005a000000008400000000000000000),true⟩⟩,⟨⟨packedWord(9,0,288230436624851271,0x0),true⟩,⟨packedWord(9,0,288230452018014061,0x0),true⟩⟩,⟨⟨packedWord(9,37,288230547950403584,0x100000000080000000040000000010000000010000000004000000000000000001000000000800000000),true⟩,⟨packedWord(9,37,288230582310141952,0x100000000080000000040000000010000000010000000004000000000000000001000000000800000000),true⟩⟩,⟨⟨packedWord(9,38,288230393331580928,0x3c00000000b000000001c00000000700000000340000000050000000014000000003000000000000000000),true⟩,⟨packedWord(9,39,288230410511450112,0x58000000007000000000e000000001c00000000380000000030000000006000000000c000000000000000000),true⟩⟩⟩
def q79xLeaf : LeafData := ⟨⟨⟨q79xRead1,q79xRead2⟩,⟨⟨packedWord(9,0,288230376151711744,0x0),true⟩,⟨q79xRead3,q79xRead4⟩⟩,⟨⟨packedWord(9,38,288230376151711744,0x39500000008f000000018c00000006300000002e900000003700000000dc00000002bc0000000000000000),true⟩,⟨q79xRead5,q79xRead6⟩⟩,⟨packedWord(9,0,288246311102838836,0x0),packedWord(9,0,288250367272216987,0x0)⟩,⟨q79xRead8,q79xRead9⟩,⟨⟨q79xRead10,⟨q79xRead11,q79xRead12⟩⟩,⟨q79xRead13,⟨q79xRead14,q79xRead15⟩⟩⟩,⟨q79xRead16,q79xRead17⟩,⟨q79xRead18,q79xRead19⟩,⟨⟨packedWord(9,45,288232722667623848,0x53666202d386b845979fbc349754cdef20448a5e4d82187f02be6980bf3f98e33b48be99666a338b4d98f29c7),packedWord(9,46,288233056471150018,0x41c19a69254222af7e0e230843d3443cb4066b25a23c711ba835911484434ca5b97c162c1add942b9fd1ea4da5a)⟩,⟨packedWord(9,40,288238376866393979,0xebb7d67ae895cb2b6cec6a8cfeb1ed6c8b047549c0dd5fac5a412e0a498d432d3a2b3836531f6ae60000000000),packedWord(9,41,288240466588933652,0x156b217c42175c9c6ee62269ea5fbed538ef3a2221214dd063483313dbf6531a098f1dbd095e38535ce0000000000)⟩,⟨packedWord(9,41,288234774198222848,0x1249249249200000000004924924924d555555555524924924929249249249),packedWord(9,41,288235402490581578,0x1861861861800000000006186186186750750750758618618618c30c30c30c)⟩,⟨packedWord(9,0,288230376151711744,0x0),true⟩,⟨packedWord(9,36,288230712805995527,0xc202d8cb9c202d8cb9c202d8cb9647bda993c202d8cb9647bda993000000000647bda993647bda993),true⟩⟩⟩,⟨⟨q79xRead20,none⟩,⟨⟨q79xRead21,q79xRead22⟩,⟨q79xRead23,q79xRead24⟩,q79xRead25,q79xRead26,⟨packedWord(9,45,288234306811043610,0x9b0ac5486f0c22ce43d69c6116721eb4e08109501e8e2bbed6a3b7c95df6b51dbe4f32fa11486bf0f948fee7e),packedWord(9,46,288234861018155078,0x7147778c2cc38b3aa921350e2ceaa484d40b50c3ab6b31c61ceecbab071873bb2eac2279308db856716f3d63d99)⟩,⟨packedWord(9,35,288231195937203019,0x4c0eee243464829248501a11d84a03423b0b5e4e6b9c119fbd8c8233f7b190353a4ef0000000000),packedWord(9,35,288231195937325265,0x4c0eefa5846482a864501a136a8a03426d535e4e7c9d119fbde4e233f7bc9c353a4ffb000000000)⟩,⟨packedWord(9,35,288231196029177733,0x651869a436b1a617866b14ca500d62994a04bb7384e71b23ec6e63647d8dcc43c1428f800000000),packedWord(9,35,288231196029300007,0x65186ba676b1a639506b14cc6a4d62998d4cbb739ce11b23ecf663647d9ecc43c143e3000000000)⟩⟩,⟨⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,33,288231457018389330,0x111b3434600000000446cd0d1c4921a99d11b3434688d9a1a3),packedWord(9,32,288231462592103557,0x6e2a32b2000000006e2a32b2dcb483dc6e2a32b26e2a32b2),packedWord(9,32,288231459914905609,0x7b99c839000000007b99c839f7ace2237b99c8397b99c839),packedWord(9,32,288231459914905610,0x7b99c839000000007b99c839f7ace2237b99c8397b99c839)⟩,⟨packedWord(9,36,288230536406776734,0x8fd1c7147589efe9813e47200693e472006973cc71f9424c2388b424c2388b41e819fae9000000000),packedWord(9,36,288230537210577950,0xa9b2628b870cde1a3f4859f45ba4859f45ba8cd336cae2e6be9c752e6be9c7521c3a815f000000000),packedWord(9,36,288230536808260660,0x9ca72409b649bfc72a434a528d9434a528d980351c6e72990f03762990f037620216a359000000000),packedWord(9,36,288230536808260661,0x9ca72409b649bfc72a434a528d9434a528d980351c6e72990f03762990f037620216a359000000000)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,36,288231279461132741,0x50a99eeef1bb9842cb0000000004cc5d8e67369beb24f32981fdde859c193ca2beb7f40309c340b39),packedWord(9,36,288231303500394801,0x53d5d6cfe251f64f1a0000000004f0b4fae53cdf03fd737ea537478d955fe5c2c0e78d7c0a6a94ef0),packedWord(9,36,288231291453245053,0x52ae622d320d2e310c0000000004de8b9b1b3a28515c9353a04a8d89914f6872bc30c41d09ba15c75),packedWord(9,36,288231291453245054,0x52ae622d320d2e310c0000000004de8b9b1b3a28515c9353a04a8d89914f6872bc30c41d09ba15c75)⟩⟩,⟨packedWord(9,35,288231195937203019,0x4c0eee243464829248501a11d84a03423b0b5e4e6b9c119fbd8c8233f7b190353a4ef0000000000),packedWord(9,35,288231196029300007,0x65186ba676b1a639506b14cc6a4d62998d4cbb739ce11b23ecf663647d9ecc43c143e3000000000),packedWord(9,35,288231195980761162,0x583201bd457d4e000e5d266a668ba4cd4cd406695f551624938ae2c492715c3c4ccbed000000000),packedWord(9,35,288231195980761163,0x583201bd457d4e000e5d266a668ba4cd4cd406695f551624938ae2c492715c3c4ccbed000000000)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q79xLeafValid : q79xLeaf.Valid 9 := ⟨⟨⟨q79xRead1Ok,q79xRead2Ok⟩,⟨q79xRead3Ok,q79xRead4Ok⟩,⟨q79xRead5Ok,q79xRead6Ok⟩,⟨q79xRead8Ok,q79xRead9Ok⟩,⟨⟨q79xRead10Ok,⟨q79xRead11Ok,q79xRead12Ok⟩⟩,⟨q79xRead13Ok,⟨q79xRead14Ok,q79xRead15Ok⟩⟩⟩,⟨q79xRead16Ok,q79xRead17Ok⟩,⟨q79xRead18Ok,q79xRead19Ok⟩⟩,⟨⟨q79xRead20Ok,(by intro t ht; cases ht)⟩,⟨⟨q79xRead21Ok,q79xRead22Ok⟩,⟨q79xRead23Ok,q79xRead24Ok⟩,q79xRead25Ok,q79xRead26Ok⟩⟩,(by intro t ht; cases ht)⟩
def q79xPay : BasicRead := ⟨⟨q79xRead27,q79xRead28⟩,⟨q79xRead29,q79xRead30⟩,(.right ⟨packedWord(9,35,288231450593580074,0x531735070000000000bd9dd423d7b3ba847a69fe8016302dce7d0605b9cfa1f3aa3e48472d4372f),packedWord(9,37,288231482423842555,0x13d3da4b96778bd26f29b840e1084dc207084312d1e6d792caaf0e5a16557872d048b00a374000000000)⟩ ⟨⟨packedWord(9,35,288231195937203019,0x4c0eee243464829248501a11d84a03423b0b5e4e6b9c119fbd8c8233f7b190353a4ef0000000000),packedWord(9,35,288231196029300007,0x65186ba676b1a639506b14cc6a4d62998d4cbb739ce11b23ecf663647d9ecc43c143e3000000000)⟩,⟨packedWord(9,35,288231358631440338,0x6cc5590440f898a81ff8da35a82cf0865474cc7aca3b014ccf15f146a2b3b2d502b9f),packedWord(9,35,288231382905648312,0xfc0e553620d0b25840000000016e023625910eaf1cb50d194b0d6046bd6a901cac61c10746f17c)⟩⟩),⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩,⟨packedWord(9,0,288230376151711744,0x0),packedWord(9,0,288230376151711744,0x0)⟩⟩
theorem q79xPayValid : q79xPay.Valid 9 := ⟨⟨q79xRead27Ok,q79xRead28Ok⟩,⟨q79xRead29Ok,q79xRead30Ok⟩⟩
theorem q79xCheck : Mixed.ExactPayment.tiny q79xLeaf 9 pMidSix .small q79xInput q79xPay = true := by decide +kernel
theorem q79xDone  : Solved pMidSix .small 1 9 q79xInput := Mixed.ExactPayment.tiny_sound q79xLeafValid q79xPayValid q79xCheck
end FreeOrder.FullInfo.Packed.GenSixSmall
