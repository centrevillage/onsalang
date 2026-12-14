#[repr(C)] pub struct Arr8 { a: [f32; 8] }
#[unsafe(link_section = ".data.onsa_ram")]
#[used] static S: Arr8 = Arr8 { a: [0.0,1.0,2.0,3.0,4.0,5.0,6.0,7.0] };
#[unsafe(no_mangle)] pub extern "C" fn rs(i: usize) -> f32 { S.a[i & 7] }
